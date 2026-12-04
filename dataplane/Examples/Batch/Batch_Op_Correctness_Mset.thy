theory Batch_Op_Correctness_Mset

imports
  Batch_Op
  Dataplane_Core.Consumes
  Dataplane_Core.Progress
  Dataplane_Core.Produces
  Dataplane_Core.Outputs
  Dataplane_Core.Timely_Collections
  Dataplane_Core.OCapsReorder
  Dataplane_Core.Init
  Dataplane_Core.Mset_Op
  "../../Lib/SimulationProofMethods"
  "HOL-ex.Sketch_and_Explore"
begin
no_notation shiftr (infixl \<open>>>\<close> 55)

declare if_cong[cong]
declare filter_True[simp del] filter_False[simp del] list_emb_Nil2[simp del]
  BULK_BENQ_right_empty[simp del] BULK_BENQ_left_empty[simp del] in_filter_zmset_in_zmset[simp del]  pos_filter_zmset_pos_zmset[simp del]
  neg_filter_zmset_neg_zmset[simp del] set_antichain1[simp del] set_antichain2[simp del] mset_set.infinite[simp del]

section \<open>Generalized Correctness\<close>

definition \<open>raw_summary = (\<lambda>l1 l2.
   if l1 = Loc (0 :: 2) (Src (0 :: 1)) \<and> l2 = Loc (1 :: 2)  (Trg (0 :: 1)) 
    then [0 :: _ :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, ccompare, bot}]
   else if l1 = Loc 0 (Trg 0) \<and> l2 = Loc 0 (Src 0)
    then [0]
   else if l1 = Loc 1 (Trg 0) \<and> l2 = Loc 1 (Src 0)
    then [0]
   else [])\<close>

subsection \<open>Topology Facts\<close>

text \<open>Simp rules about the concrete two-node summary topology.\<close>

lemma antichain_from_list_pair_set_singleton[simp]:
  \<open>{(nid' :: 2, p' :: 1). antichain_from_list (if nid' = 0 then [0] else []) \<noteq> {}\<^sub>A} = {(0, 0)}\<close>
  apply (auto 10 10 simp add: if_distrib antichain_from_list_singleton)
  apply presburger
  done


lemma weights_to_graph_fun_to_next[simp]:
  \<open>weights_to_graph_fun
          (\<lambda>l1 l2.
              if 0 \<in>\<^sub>A antichain_from_list
                         (if 0 \<le> node l1 \<and> node l1 < 1 \<and> 0 \<le> node l2 \<and> node l2 < 1 then if node l1 = 0 \<and> node l2 = 0 \<and> Locations.is_Trg (port l1) \<and> is_Src (port l2) then [0] else []
                          else if 1 \<le> node l1 \<and> 1 \<le> node l2 then if node l1 = 1 \<and> node l2 = 1 \<and> Locations.is_Trg (port l1) \<and> is_Src (port l2) then [0] else []
                               else if 0 \<le> node l1 \<and> node l1 < 1 \<and> 1 \<le> node l2 \<and> is_Src (port l1) \<and> Locations.is_Trg (port l2)
                                    then case if node l1 = 0 then Some (0, 1) else None of None \<Rightarrow> [] | Some (offset, q) \<Rightarrow> if node (l2 :: (2, 1) location) = 1 + offset \<and> q = idp (port l2) then [0] else [] else [])
              then antichain_from_list [0] else {}\<^sub>A) = 
   (\<lambda> l. 
     if l = Loc (0 :: 2) (Src (1 :: 1)) then [Loc 1 (Trg 1)] else
     if l = Loc 0 (Trg 0) then [Loc 0 (Src 0)] else
     if l = Loc 1 (Trg 0) then [Loc 1 (Src (0 :: 1))] else 
     [])\<close>
  apply (rule ext)
  unfolding weights_to_graph_fun_def enum_location_def enum_num1_def Enum.enum_prod_def 
  subgoal for l
    using loc_2_1_cases[where l=l] apply -
    apply (elim disjE; hypsubst_thin)
    unfolding enum_location_def enum_port_def Numeral_Type.enum_num1_def comp_def Enum.enum_prod_def
    by (auto; code_simp?)+
  done

lemma bi_unique_op_conn_2_1[simp]:
  \<open>bi_unique
        (op_conn
          (\<lambda>(x :: (2, 1) location) (xa :: (2, 1) location).
              antichain_from_list
               (if 0 \<le> node x \<and> node x < 1 \<and> 0 \<le> node xa \<and> node xa < 1 then if node x = 0 \<and> node xa = 0 \<and> Locations.is_Trg (port x) \<and> is_Src (port xa) then [0] else []
                else if 1 \<le> node x \<and> 1 \<le> node xa then if node x = 1 \<and> node xa = 1 \<and> Locations.is_Trg (port x) \<and> is_Src (port xa) then [0] else []
                     else if 0 \<le> node x \<and> node x < 1 \<and> 1 \<le> node xa \<and> is_Src (port x) \<and> Locations.is_Trg (port xa)
                          then case if node x = 0 then Some (0, 1) else None of None \<Rightarrow> [] | Some (offset, q) \<Rightarrow> if node xa = 1 + offset \<and> q = idp (port xa) then [0] else [] else [])))\<close>
  unfolding bi_unique_def
  apply safe
  subgoal
    apply (simp only: if_distrib[of antichain_from_list] location.simps port.simps op_conn.simps image_iff split_beta split: prod.splits if_splits port.splits; simp?)
    by (auto simp add: if_distrib[of antichain_from_list] split: if_splits)
  subgoal
    by (simp only: if_distrib[of antichain_from_list] location.simps port.simps op_conn.simps image_iff split_beta split: prod.splits if_splits port.splits; simp?)
  subgoal
    by (simp only: if_distrib[of antichain_from_list] location.simps port.simps op_conn.simps image_iff split_beta split: prod.splits if_splits port.splits; simp?)
  subgoal
    by (simp only: if_distrib[of antichain_from_list] location.simps port.simps op_conn.simps image_iff split_beta split: prod.splits if_splits port.splits; simp?)
  done

lemma dataflow_tree_to_graph_to_raw_summary[simp]:
  \<open>dataflow_tree_to_graph (Comp [(0, 1) \<mapsto> (0, 1)] (Logic op1 default_internal_summary) (Logic op2 default_internal_summary)) = raw_summary\<close>
  unfolding dataflow_tree_to_graph_def Let_def default_internal_summary_def comp_def                                               
  apply (simp only: split: if_splits prod.splits)
  apply (intro allI impI conjI)
  subgoal for x su
    apply (rule ext)+
    apply simp
    apply (elim conjE)
    apply hypsubst_thin
    subgoal premises prems for l1 l2
      apply (cases l1; cases l2)
      apply simp
      subgoal for nid1 p1 nid2 p2
        apply (cases p1; cases p2; simp)
           apply (auto simp add: raw_summary_def split: if_splits)
          apply code_simp+
        done
      done
    done
  subgoal for x su
    apply simp
    apply (rule FalseE)
    apply (safe; hypsubst_thin?)
    subgoal
      apply (subst (asm) weights_to_graph_fun_to_next)
      apply simp
      apply code_simp
      apply eval
      done
    subgoal for l1 l2
      apply (cases l1; cases l2)
      apply simp
      subgoal for nid1 lp1 nid2 lp2
        by (cases lp1; cases lp2; simp add: incomparable_def if_distrib split: if_splits)
      done
    subgoal for nid
      by (clarsimp simp add: image_iff split_beta split: prod.splits if_splits port.splits)
    subgoal 
      by simp
    done
  done 

(* The same equation keyed on the notation wire, which also occurs in goals. *)
lemma dataflow_tree_to_graph_to_raw_summary_tscomp[simp]:
  \<open>dataflow_tree_to_graph (Logic op1 default_internal_summary \<sqdot>\<^bsub>1\<^esub> Logic op2 default_internal_summary) = (raw_summary :: (2, 1) location \<Rightarrow> (2, 1) location \<Rightarrow> _ list)\<close>
  unfolding tscomp_op_wire_eq by (rule dataflow_tree_to_graph_to_raw_summary)

lemma outputs_at_target_raw_summary[simp]:
  \<open>outputs_at_target (antichain_from_list oo raw_summary) os = (\<lambda> p. if p = (1, 0) then outpu (os 0) 0 else [])\<close>
  unfolding outputs_at_target_def raw_summary_def
  apply (rule ext)
  apply (auto simp add: antichain_from_list_singleton split: prod.splits if_splits)
  done

lemma dataflow_topology_raw_summary:
  \<open>dataflow_topology (antichain_from_list \<circ>\<circ> raw_summary) (-+-)\<close>
  using dataflow_topology_from_tree.dataflow_topology_axioms dataflow_tree_to_graph_to_raw_summary
  by metis

lemma raw_summary_same_location:
  \<open>(antichain_from_list \<circ>\<circ> raw_summary) loc loc = {}\<^sub>A\<close>
  by (auto simp add: raw_summary_def)

lemma reachable_locations_raw_summary:
  \<open>reachable_locations (antichain_from_list \<circ>\<circ> raw_summary) = UNIV\<close>
    using loc_2_1_cases is_empty_antichain_not_empty_list
    by (fastforce simp add: reachable_locations_def raw_summary_def)

subsection \<open>Output Batches\<close>

text \<open>Collecting the outputs a batch function produces at a timestamp.\<close>

definition \<open>output_batches f F batches = (let ts = outputs_ts F (map snd batches) in
                                          concat (map (\<lambda> t. map (\<lambda> d. (d, t)) (f (map fst (filter (\<lambda> (d, t'). t' = t) batches)))) ts))\<close> 

lemma output_batchesI:
  \<open>t \<in> snd ` set batches \<Longrightarrow>
   \<not> frontier_less_equal F t \<Longrightarrow>
   d \<in> set (f (map fst (filter (\<lambda> (d, t'). t' = t) batches))) \<Longrightarrow>
   (d, t) \<in> set (output_batches f F batches)\<close>
  unfolding output_batches_def Let_def outputs_ts_def
  apply auto
  done

subsection \<open>The Generalized Correctness Lemma\<close>

text \<open>One large induction establishing correctness for the wired batch
  dataflow.\<close>

lemma dataplane_tracker_inv_clean2:
  \<open>sg = sg' \<Longrightarrow>
   (\<forall> nid. intsum (os nid) = intsum (os' nid) \<and> ocaps (os nid) = ocaps (os' nid) \<and> 
   consu (os nid) = consu (os' nid) \<and> inter (os nid) = inter (os' nid) \<and>
   produ (os nid) = produ (os' nid) \<and> input (os nid) = input (os' nid) \<and>
   outpu (os nid) = outpu (os' nid) \<and> front (os nid) = front (os' nid)) \<Longrightarrow>
   dataplane_tracker_inv os cbufs sg \<longleftrightarrow> dataplane_tracker_inv os' cbufs sg'\<close>
  apply hypsubst
  apply (rule dataplane_tracker_inv_clean)
  apply assumption
  done

abbreviation \<open>(comp_wire :: 2 + 2 \<times> 1 \<Rightarrow> (2 + 2 \<times> 1) option) \<equiv>
  case_sum (\<lambda>_. None) (\<lambda>(nid, p). case if nid = 0 then Some (0, 1) else None of
    None \<Rightarrow> None
  | Some (offset, q) \<Rightarrow> Some (Inr (1 + offset, q)))\<close>

lemma ran_comp_wire:
  \<open>ran comp_wire = {Inr (1, 1)}\<close>
proof -
  have \<open>comp_wire (Inr (0, 1)) = Some (Inr (1, 1))\<close> by simp
  moreover have \<open>comp_wire x = None\<close> if \<open>x \<noteq> Inr (0, 1)\<close> for x using that by (simp split: sum.splits)
  ultimately show ?thesis unfolding ran_def using Collect_cong Set.empty_def insert_Collect
      option.simps(1,2) by (smt (verit, del_insts))
qed

lemma batch_op_num1:
  \<open>batch_op [1 :: 1] f id os = builder_op True {|1|} {|1|} os
    (\<lambda>os. batch_op_logic [1] f id os
      (\<lambda>p. filter (\<lambda>t. \<not>frontier_less_equal (front os 1) t) (ocaps os 1)))\<close>
  unfolding batch_op_def notifier_op_def by simp

definition batch_op_batches where
  \<open>batch_op_batches f os caps p t =
  f (map (de1 os \<circ> fst) (filter (\<lambda>(d, t'). t' = t \<and> t \<in> set (caps p)) (input os p)))\<close>

definition batch_op_ts where
  \<open>batch_op_ts os caps p = remdups (map snd (filter (\<lambda>(d, t). t \<in> set (caps p)) (input os p)))\<close>

definition batch_op_outputs where
  \<open>batch_op_outputs ps batches batches_ts =
  concat (map (\<lambda>p. concat (map (\<lambda>t. map (\<lambda>x. (x, Cap t p)) (batches p t)) (batches_ts p))) ps)\<close>

definition batch_op_drops where
  \<open>batch_op_drops ps caps = concat (map (\<lambda>p. map (\<lambda>t. Cap t p) (caps p)) ps)\<close>

lemma batch_op_logic_alt:
  \<open>batch_op_logic ps f g os caps =
  (let caps' = g caps in if \<exists>p. p \<in> set ps \<and> caps' p \<noteq> [] then
    let os' = os\<lparr>input := \<lambda>p. filter (\<lambda>(d, t). t \<notin> set (caps' p)) (input os p)\<rparr>;
        outs = batch_op_outputs ps (batch_op_batches f os caps') (batch_op_ts os caps');
        drops = batch_op_drops ps caps'
    in {|trace (STR ''outs: '' + show_nat (length outs) + STR '' , drops: '' + show_nat (length drops))
      (drop_caps (produces os' (map (\<lambda>(d, cap). (en2 os' d, cap)) outs)) drops)|}
  else trace (STR ''No capabilities'') {||})\<close>
  unfolding batch_op_logic_def batch_op_batches_def batch_op_ts_def batch_op_outputs_def
    batch_op_drops_def by metis

(* TODO: Move. *)
lemma frontier_less_equal_bots[simp]:
  \<open>frontier_less_equal (antichain (set bots)) t\<close>
  using frontier_less_equal_iff2 set_bots_bot_antichain by blast

(* TODO: Move. *)
lemma filter_const:
  \<open>filter (\<lambda>x. P) xs = (if P then xs else [])\<close>
  by (cases P; simp add: filter_True filter_False)

(* TODO: Move. *)
lemma dataplane_tracker_inv_produces_drops':
  assumes \<open>dataflow_topology (summ sg) (-+-)\<close>
    \<open>graph_summar_nt (summ sg) (nxt sg) os\<close>
    \<open>nxt sg = graph_to_nxt (summ sg)\<close>
    \<open>dataplane_tracker_inv os cbufs sg\<close>
    \<open>os' = os(nid := os nid\<lparr>outpu := noutput, ocaps := nocaps, input := ninput, produ := nprodu, inter := ninter\<rparr>)\<close>
    \<open>noutput = (\<lambda>p. outpu (os nid) p @ oputs p)\<close>
    \<open>nocaps = (\<lambda>p. list_diff (ocaps (os nid) p) (drops p))\<close>
    \<open>ninput = (\<lambda>p. filter (\<lambda>(_, t). t \<notin> set (drops p)) (input (os nid) p))\<close>
    \<open>nprodu = produ (os nid) @ produs\<close>
    \<open>ninter = operator_state.inter (os nid) @ concat (map (\<lambda>p. map (\<lambda>os. (p, os, - 1)) (drops p)) enum_class.enum)\<close>
    \<open>\<forall>p. mset (drops p) \<subseteq># mset (ocaps (os nid) p)\<close>
    \<open>\<forall>(p, t, m) \<in> set produs. 0 < m \<and> t \<in> set (ocaps (os nid) p)\<close>
    \<open>\<forall>p. snd ` set (oputs p) \<subseteq> set (ocaps (os nid) p)\<close>
    \<open>\<forall>p. to_zmset (map snd (oputs p)) = zmset (map snd (filter (\<lambda>x. p = fst x) produs))\<close>
  shows \<open>dataplane_tracker_inv os' cbufs sg\<close>
  unfolding assms(5) by (rule dataplane_tracker_inv_produces_drops[OF assms(1)])
    (use assms(2-4,6-) in \<open>fast+\<close>)

(* TODO: Move. *)
lemma dataplane_tracker_inv_consumes':
  \<open>dataflow_topology (summ sg) (-+-) \<Longrightarrow> graph_summar_nt (summ sg) (nxt sg) os \<Longrightarrow>
  dataplane_tracker_inv os cbufs sg \<Longrightarrow> os' = os(nid := consumes (os nid) p t d) \<Longrightarrow>
  cbufs' = BTL (nid, p) cbufs \<Longrightarrow> cbufs (nid, p) = (d, t) # xs \<Longrightarrow>
  dataplane_tracker_inv os' cbufs' sg\<close>
  using dataplane_tracker_inv_consumes by fast

(* TODO: Move. *)
lemma dataplane_tracker_inv_progress':
  \<open>dataflow_topology (summ sg) (-+-) \<Longrightarrow> graph_summar_nt (summ sg) (nxt sg) os \<Longrightarrow>
  dataplane_tracker_inv os cbufs sg \<Longrightarrow> os' = os(nid := fst (obtain_progress (os nid))) \<Longrightarrow>
  st = snd (obtain_progress (os nid)) \<Longrightarrow>
  sg' = sg\<lparr>pt_tr := change_multiplicities (summ sg) (extract_progress nid (nxt sg) st) (pt_tr sg)\<rparr> \<Longrightarrow>
  dataplane_tracker_inv os' cbufs sg'\<close>
  using dataplane_tracker_inv_progress by fast

(* TODO: Move. *)
lemma dataplane_tracker_inv_front_update':
  \<open>dataflow_topology (summ sg) ((-+-) :: 't :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, order_ccompare, bot} \<Rightarrow> _) \<Longrightarrow>
  graph_summar_nt (summ sg) (nxt sg) os \<Longrightarrow>
  dataplane_tracker_inv os cbufs sg \<Longrightarrow> reachable_locations (summ sg) = UNIV \<Longrightarrow>
  propagate_all (summ sg) (pt_tr sg) = Some c \<Longrightarrow> sg' = sg\<lparr>pt_tr := c\<rparr> \<Longrightarrow>
  os' = os(nid := (os nid)\<lparr>front := frontier \<circ> (\<lambda>p. c_imp c (Loc nid (Trg p)))\<rparr>) \<Longrightarrow>
  dataplane_tracker_inv os' cbufs sg'\<close>
  using dataplane_tracker_inv_front_update by fast

(* TODO: Move. *)
lemma dataplane_tracker_inv_mints':
  \<open>dataflow_topology (summ sg) (-+-) \<Longrightarrow> graph_summar_nt (summ sg) (subgraph.nxt sg) os \<Longrightarrow>
  dataplane_tracker_inv os cbufs sg \<Longrightarrow> 0 < m \<Longrightarrow> \<exists>t'\<in>set (ocaps (os nid) p). t' \<le> t \<Longrightarrow>
  os' = os(nid := (os nid)\<lparr>ocaps := (ocaps (os nid))(p := ocaps (os nid) p @ replicate m t),
  inter := operator_state.inter (os nid) @ [(p, t, int m)]\<rparr>) \<Longrightarrow> dataplane_tracker_inv os' cbufs sg\<close>
  using dataplane_tracker_inv_mints by blast

(* TODO: Move. *)
lemma cfilter_cfilter':
  \<open>cfilter P (cfilter Q X) = cfilter (\<lambda>x. P x \<and> Q x) X\<close>
  by force

(* TODO: Move. *)
lemma sum_eq_single: 
  assumes \<open>finite A\<close> \<open>a \<in> A\<close> \<open>f a = x\<close> \<open>\<And>a'. a' \<in> A \<Longrightarrow> a' \<noteq> a \<Longrightarrow> f a' = 0\<close>
  shows \<open>sum f A = x\<close>
proof -
  have \<open>sum f A = sum f {a}\<close> by (rule sum.mono_neutral_cong) (use assms in auto)
  then show ?thesis by (simp add: \<open>f a = x\<close>)
qed

(* TODO? Use the same \<open>ltaken\<close> constant. *)
lemma ltaken_ltaken_eq[simp]:
  \<open>CSet_LList_Impl.ltaken n lxs = Countable_Multiset.ltaken n lxs\<close>
  by (induction n lxs rule: ltaken.induct) simp_all

(* TODO: Move. *)
lemma timely_input_stream_take_until_below_frontier:
  assumes \<open>timely_input_stream (lxs :: ('t :: order, 'd) event llist) C\<close>
  obtains n where \<open>enat n \<le> llength lxs\<close> \<open>\<not>frontier_less_equal (frontier (zmset_of (C
  + event.time `# filter_mset is_Mint (mset (ltaken n lxs))
  - event.time `# filter_mset is_Drop (mset (ltaken n lxs))))) t\<close>
  \<open>\<And>d. Data t d \<in> lset lxs \<Longrightarrow> Data t d \<in> set (ltaken n lxs)\<close>
  \<open>map data (filter (\<lambda>e. is_Data e \<and> event.time e = t) (ltaken n lxs)) = coll lxs t\<close>
proof -
  have \<open>map fst (filter (\<lambda>(_, t'). t' = t) (map (case_event (\<lambda>t d. (d, t)) (\<lambda>_. undefined) (\<lambda>_. undefined))
  (filter is_Data (CSet_LList_Impl.ltaken n lxs))))
  = map data (filter (\<lambda>e. is_Data e \<and> event.time e = t) (ltaken n lxs))\<close> (is \<open>?lhs = ?rhs\<close>) for n
    by (auto simp add: filter_map event.time_def split: event.splits)
  then show ?thesis using that timely_input_stream_advances_frontier_full[OF assms, of t] by auto
qed

(* TODO: Move. *)
lemma fun_upd_num1[simp]:
  \<open>f(p :: 1 := x) = (\<lambda>_. x)\<close>
  by (simp add: fun_eq_iff)

(* TODO: Move to Cmset_Utils. *)
lemma cmset_minus_subset_left:
  assumes \<open>M \<le> M'\<close>
  shows \<open>cmset (M - N) \<subseteq> cmset (M' - N)\<close>
proof
  fix x
  assume \<open>x \<in> cmset (M - N)\<close>
  then show \<open>x \<in> cmset (M' - N)\<close>
  proof (cases rule: in_cmset_minus_elim)
    case (less n m)
    then have \<open>cmcount N x < cmcount M' x\<close> using \<open>M \<le> M'\<close> less_le_trans enat_ord_simps(2)
      unfolding less_eq_cmset_def by metis
    then show ?thesis by (rule cmcount_less_in_cmset_minus)
  next
    case infinity
    then have \<open>cmcount M' x = \<infinity>\<close> using \<open>M \<le> M'\<close>  enat_ord_simps(5) unfolding less_eq_cmset_def
      by metis
    then show ?thesis by (rule cmcount_infinity_in_cmset_minus)
  qed
qed

(* TODO: Move to Cmset_Utils. *)
lemma cmset_minus_subset_right:
  assumes \<open>N \<le> N'\<close>
  shows \<open>cmset (M - N') \<subseteq> cmset (M - N)\<close>
proof
  fix x
  assume \<open>x \<in> cmset (M - N')\<close>
  then show \<open>x \<in> cmset (M - N)\<close>
  proof (cases rule: in_cmset_minus_elim)
    case (less n' m)
    then have \<open>cmcount N x < cmcount M x\<close> using \<open>N \<le> N'\<close> enat_ile le_less_trans enat_ord_simps(1,2)
      unfolding less_eq_cmset_def by metis
    then show ?thesis by (rule cmcount_less_in_cmset_minus)
  next
    case infinity
    then show ?thesis by (rule cmcount_infinity_in_cmset_minus)
  qed
qed

(* TODO: Move to Cmset_Utils. *)
lemma cmset_less_eq_plus:
  \<open>(M :: _ cmset) \<le> M + N\<close>
  unfolding less_eq_cmset_def cmcount_plus by fastforce

(* TODO: Move. *)
lemma dataplane_tracker_inv_cong:
  \<open>(\<And>nid. intsum (os nid) = intsum (os' nid) \<and> mset \<circ> ocaps (os nid) = mset \<circ> ocaps (os' nid)
  \<and> consu (os nid) = consu (os' nid) \<and> mset (inter (os nid)) = mset (inter (os' nid))
  \<and> produ (os nid) = produ (os' nid) \<and> outpu (os nid) = outpu (os' nid)
  \<and> front (os nid) = front (os' nid)) \<Longrightarrow>
  dataplane_tracker_inv os cbufs sg \<longleftrightarrow> dataplane_tracker_inv os' cbufs sg\<close>
  by (subst dataplane_tracker_inv_clean_reorder_inter[where os'=\<open>\<lambda>nid. (os' nid)\<lparr>ocaps := ocaps (os nid)\<rparr>\<close>], simp)
    (subst dataplane_tracker_inv_clean_reorder_ocaps[where os'=os']; simp add: comp_def fun_eq_iff)

(* TODO? Use wbisim_coinduct_upto'' proof method. *)
lemma correctness_gen:
  fixes lxs :: \<open>('t :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, order_ccompare, bot}, 'd1) event llist\<close>
    and f :: \<open>'d1 buf \<Rightarrow> 'd2 buf\<close>
    and os_input :: \<open>(1, 'd1 + 'd2, 'd1, 't) input_state\<close>
    and os_batch :: \<open>(1, 'd1 + 'd2, 'd1, 'd2, 't) operator_state_ty2\<close>
    and os :: \<open>2 \<Rightarrow> (1, 'd1 + 'd2, 't) operator_state\<close>
    and chns :: \<open>2 \<times> 1 \<Rightarrow> (('d1 + 'd2) \<times> 't) list\<close>
    and sg :: \<open>(2, 1, 't) subgraph\<close>
  assumes
    \<open>summ sg = antichain_from_list \<circ>\<circ> raw_summary\<close>
    \<open>nxt sg = graph_to_nxt (summ sg)\<close>
    \<open>os_input = operator_state.extend (os 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
    \<open>os_batch = operator_state.extend (os 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
    \<open>ty1_check os_input (curry cbufs 0)\<close>
    \<open>ty2_check os_batch (curry cbufs 1)\<close>
    \<open>\<forall>n. intsum (os n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
    \<open>input (os 0) = (\<lambda>_. [])\<close>
    \<open>initia (os 0)\<close>
    \<open>input_ocaps_inv (os 1)\<close>
    \<open>chns = outputs_at_target (summ sg) os >> cbufs >> inputs_at_target os\<close>
    \<open>cbufs (0, 1) = []\<close>
    \<open>dataplane_tracker_inv os cbufs sg\<close>
    \<open>SP = cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1, 1), Inr d, t))
      (f (coll ((map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1))) @@- lxs) t))))
  |`| cUn (ts lxs) (snd |`| cset_from_list (chns (1, 1)))))\<close>
    \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os 1) 1))\<close>
    \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os 1) 1) t\<close>
    \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO + SP). \<exists>xs.
  cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) (S + SO + SP)) = cmset_of_list (f xs)\<close>
    \<open>timely_input_stream lxs (mset (ocaps (os 0) 1))\<close>
  shows 
    \<open>mset_op S D (dataflow_op sg (G_op f os_input os_batch cbufs)) \<approx> mset_spec_op (S + SO + SP) D\<close>
  using assms unfolding tscomp_op_wire_eq
proof (coinduction arbitrary: os sg os_input os_batch chns cbufs lxs SP SO S D rule: weakBisimWeakUptoBisimCong)
  case SIM1
  note subgraph_inv = SIM1(1,2)
  note os_inv = SIM1(3-10)
  note bufs_inv = SIM1(11,12)
  note dataplane_inv = SIM1(13)
  note sets_inv = SIM1(14-17)
  note input_stream_inv = SIM1(18)
  have dataflow_topo: \<open>dataflow_topology (summ sg) (-+-)\<close> unfolding subgraph_inv(1)
    using dataflow_topology_raw_summary .
  have graph_summar: \<open>graph_summar_nt (summ sg) (nxt sg) os\<close> using subgraph_inv(1) os_inv(5)
      graph_summar_nt[OF _ _ _ subgraph_inv(2)] dataflow_tree_to_graph_to_raw_summary by metis
  have reachable_locs: \<open>reachable_locations (summ sg) = UNIV\<close> unfolding subgraph_inv(1)
    using reachable_locations_raw_summary .
  show ?case (is \<open>wsim ((~) OO \<U> ?R OO (\<approx>)) _ _\<close>)
  proof -
    define R where \<open>R = ?R\<close>
    have \<open>\<exists>op2'. step (Out (p, 1) (d, t)) (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S (cminsert ((p, 1), d, t) D) (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch)))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>((p, 1), d, t) \<in> cmset (S - D)\<close>
      for p :: 2
        and d :: \<open>'d1 + 'd2\<close>
        and t :: 't
    proof -
      have \<open>((p, 1), d, t) \<in> cmset (S + SO + SP - D)\<close> using that
      proof (cases rule: in_cmset_minus_elim)
        case (less n m)
        then show ?thesis by (fastforce simp add: cmcount_plus add.assoc
              intro: cmcount_less_in_cmset_minus enat_less_enat_plusI)
      next
        case infinity
        then show ?thesis by (auto simp add: cmcount_plus intro: cmcount_infinity_in_cmset_minus)
      qed
      moreover have \<open>R ?op1' (mset_spec_op (S + SO + SP) (cminsert ((p, 1), d, t) D))\<close>
      proof -
        have \<open>?op1' = mset_op S (cminsert ((p, 1), d, t) D) (dataflow_op sg (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch f))))\<close>
          by (simp add: dataflow_tree_to_operator_def comp_def)
        then show ?thesis unfolding R_def using SIM1 by blast
      qed
      ultimately show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (BENQ (1, 1) (Inr (d, t)) (map Inr \<circ> cbufs))) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} (os_input\<lparr>outpu := \<lambda>_. xs\<rparr>))) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch)))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>outpu os_input 1 = (d, t) # xs\<close>
      for d :: \<open>'d1 + 'd2\<close>
        and t :: 't
        and xs :: \<open>(('d1 + 'd2) \<times> 't) buf\<close>
    proof -
      define os_input' where \<open>os_input' = os_input\<lparr>outpu := \<lambda>_. xs\<rparr>\<close>
      define os' where \<open>os' = os(0 := operator_state.truncate os_input')\<close>
      define cbufs' where \<open>cbufs' = BENQ (1, 1) (d, t) cbufs\<close>
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op sg (dataflow_tree_to_operator cbufs' (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input') (batch_dt os_batch f))))\<close>
          by (simp add: dataflow_tree_to_operator_def os_input'_def cbufs'_def BENQ_def fun_upd_def
              if_distrib)
        moreover have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os_input'_def os'_def os_inv(1) operator_state.defs)
        moreover have \<open>os_batch = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os'_def os_inv(2))
        moreover have \<open>ty1_check os_input' (curry cbufs' 0)\<close> using os_inv(3) that
          by (simp add: ty1_check_def os_input'_def os_inv(1,3) operator_state.defs cbufs'_def
              BENQ_def)
        moreover have \<open>ty2_check os_batch (curry cbufs' 1)\<close> using os_inv(3,4) that
          by (simp add: ty1_check_def ty2_check_def cbufs'_def os_inv(1,2) operator_state.defs)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os'_def os_input'_def os_inv(1,5) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close>
          by (simp add: os'_def os_input'_def os_inv(1,6) operator_state.defs)
        moreover have \<open>initia (os' 0)\<close>
          by (simp add: os'_def os_input'_def os_inv(1,7) operator_state.defs)
        moreover have \<open>input_ocaps_inv (os' 1)\<close>
          by (simp add: os'_def os_inv(8))
        moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs' >> inputs_at_target os'\<close>
          using that by (simp add: subgraph_inv(1) bufs_inv(1) os'_def os_input'_def os_inv(1)
              operator_state.defs inputs_at_target_def BULK_BENQ_def fun_eq_iff cbufs'_def BENQ_def)
        moreover have \<open>cbufs' (0, 1) = []\<close>
          by (simp add: cbufs'_def bufs_inv(2) BENQ_def)
        moreover have \<open>dataplane_tracker_inv os' cbufs' sg\<close>
          by (rule dataplane_tracker_inv_update_outputs[OF dataplane_inv _ _ _ _ graph_summar])
            (use that in \<open>auto simp add: os_inv(1) operator_state.defs os'_def os_input'_def
  fun_eq_iff cbufs'_def BENQ_def subgraph_inv(1) raw_summary_def antichain_from_list_singleton\<close>)
        moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close>
          by (simp add: os'_def sets_inv(2))
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          by (simp add: os'_def sets_inv(3))
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: os'_def os_input'_def os_inv(1) operator_state.defs input_stream_inv)
        ultimately show ?thesis unfolding R_def using subgraph_inv sets_inv(1,4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (BTL (1, 1) (map Inr \<circ> cbufs))) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id (consumes os_batch 1 t d))))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>cbufs (1, 1) \<noteq> []\<close>
        and \<open>(d, t) = BHD (1, 1) cbufs\<close>
      for d :: \<open>'d1 + 'd2\<close>
        and t :: 't
    proof -
      define os_batch' where \<open>os_batch' = consumes os_batch 1 t d\<close>
      define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
      define cbufs' where \<open>cbufs' = BTL (1, 1) cbufs\<close>
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op sg (dataflow_tree_to_operator cbufs' (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f))))\<close>
          by (simp add: dataflow_tree_to_operator_def cbufs'_def os_batch'_def BTL_def fun_upd_def
              if_distrib map_tl)
        moreover have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os'_def os_inv(1))
        moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os_batch'_def os'_def os_inv(2) operator_state.defs)
        moreover have \<open>ty1_check os_input (curry cbufs' 0)\<close> using os_inv(3)
          by (simp add: ty1_check_def cbufs'_def BTL_def)
        moreover have \<open>ty2_check os_batch' (curry cbufs' 1)\<close> using os_inv(4) that
          by (auto simp add: ty2_check_def os_batch'_def cbufs'_def BHD_def BTL_def dest!: in_set_tlD)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os'_def os_batch'_def os_inv(2,5) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os'_def os_inv(6))
        moreover have \<open>initia (os' 0)\<close> by (simp add: os'_def os_inv(7))
        moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8) by (simp add: input_ocaps_inv_def
              os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs' >> inputs_at_target os'\<close>
          using that by (auto simp add: subgraph_inv(1) bufs_inv(1) os'_def os_batch'_def os_inv(2)
              operator_state.defs cbufs'_def BULK_BENQ_def inputs_at_target_def BTL_def BHD_def)
        moreover have \<open>cbufs' (0, 1) = []\<close> by (simp add: cbufs'_def BTL_def bufs_inv(2))
        moreover have \<open>dataplane_tracker_inv os' cbufs' sg\<close>
          by (rule dataplane_tracker_inv_consumes'[OF dataflow_topo graph_summar dataplane_inv _ cbufs'_def, of _ t d \<open>tl (cbufs (1, 1))\<close>])
            (use that in \<open>auto simp add: BHD_def os'_def fun_eq_iff os_batch'_def os_inv(2) operator_state.defs\<close>)
        moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close>
          by (simp add: sets_inv(2) os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          by (simp add: sets_inv(3) os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: input_stream_inv os'_def)
        ultimately show ?thesis unfolding R_def using subgraph_inv sets_inv(1,4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} (os_input'\<lparr>front := front os_input, initia := True\<rparr>))) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch)))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>initia os_input\<close>
        and os_input': \<open>os_input' |\<in>| ooo_input_op_logic {|1|} os_input\<close>
      for os_input' :: \<open>(1, 'd1 + 'd2, 'd1, 't) input_state\<close>
    proof -
      define os' where \<open>os' = os(0 := operator_state.truncate os_input')\<close>
      have \<open>?op1' = mset_op S D (dataflow_op sg (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input') (batch_dt os_batch f))))\<close>
        using that(1) ooo_input_op_logic_collapse[OF os_input']
        by (simp add: dataflow_tree_to_operator_def comp_def)
      moreover have \<open>os_batch = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
        by (simp add: os'_def os_inv(2))
      moreover have \<open>input_ocaps_inv (os' 1)\<close> by (simp add: os'_def os_inv(8))
      moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close>
        by (simp add: os'_def sets_inv(2))
      moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not> frontier_less_equal (front (os' 1) 1) t\<close>
        by (simp add: os'_def sets_inv(3))
      note * = calculation this
      consider (LNil) \<open>es os_input 1 = LNil\<close> \<open>ocaps os_input 1 \<noteq> []\<close>
        \<open>os_input' = drop_caps os_input (map (\<lambda>t. Cap t 1) (ocaps os_input 1))\<close>
        | (LCons_Data) t d lxs' where \<open>es os_input 1 = LCons (Data t d) lxs'\<close>
          \<open>os_input' = produces (os_input\<lparr>es := \<lambda>_. lxs'\<rparr>) [(Inl d, Cap t 1)]\<close>
        | (LCons_Drop) t lxs' where \<open>es os_input 1 = LCons (Drop t) lxs'\<close>
          \<open>os_input' = drop_caps (os_input\<lparr>es := \<lambda>_. lxs'\<rparr>) [Cap t 1]\<close>
        | (LCons_Mint) t lxs' where \<open>es os_input 1 = LCons (Mint t) lxs'\<close>
          \<open>os_input' = add_caps (os_input\<lparr>es := \<lambda>_. lxs'\<rparr>) [Cap t 1]\<close> using os_input'
        unfolding ooo_input_op_logic_def by (clarsimp simp add: os_inv(1) operator_state.defs
            split: llist.splits event.splits if_splits)
      then have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof cases
        case LNil
        then have \<open>lxs = LNil\<close> by (simp add: os_inv(1) operator_state.defs)
        moreover from this have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. LNil\<rparr>\<close>
          by (simp add: LNil(3) os'_def os_inv(1) drop_caps_def operator_state.defs)
        moreover have \<open>ty1_check os_input' (curry cbufs 0)\<close> using os_inv(3)
          by (simp add: ty1_check_def LNil(3))
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(1,5) os'_def LNil(3) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(1,6) os'_def LNil(3)
              operator_state.defs)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(1,7) os'_def LNil(3) operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
          by (auto simp add: subgraph_inv(1) bufs_inv(1) os_inv(1) os'_def LNil(3)
              inputs_at_target_def operator_state.defs)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_drop_caps_all[OF dataflow_topo graph_summar subgraph_inv(2) dataplane_inv, of _ 0 1])
            (auto simp add: os_inv(1) os'_def LNil(3) operator_state.defs drop_caps_def)
        moreover have \<open>timely_input_stream LNil (mset (ocaps (os' 0) 1))\<close>
          by (simp add: os_inv(1) os'_def LNil(3) operator_state.defs drop_caps_def)
        ultimately show ?thesis unfolding R_def using * subgraph_inv os_inv(4) bufs_inv(2)
            sets_inv(1,4) by blast
      next
        case LCons_Data
        define chns' where \<open>chns' = BENQ (1, 1) (Inl d, t) chns\<close>
        have lxs: \<open>lxs = LCons (Data t d) lxs'\<close> using LCons_Data(1) by (simp add: os_inv(1) operator_state.defs)
        moreover have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs'\<rparr>\<close>
          by (simp add: LCons_Data(2) os'_def os_inv(1) produces_def operator_state.defs fun_eq_iff)
        moreover have \<open>ty1_check os_input' (curry cbufs 0)\<close> using os_inv(3)
          by (simp add: ty1_check_def LCons_Data(2) os_inv(1) operator_state.defs)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(1,5) os'_def LCons_Data(2) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(1,6) os'_def LCons_Data(2)
              operator_state.defs)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(1,7) os'_def LCons_Data(2) operator_state.defs)
        moreover have \<open>chns' = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
          by (simp add: subgraph_inv(1) bufs_inv(1) chns'_def os_inv(1) os'_def LCons_Data(2)
              inputs_at_target_def operator_state.defs BULK_BENQ_def BENQ_def fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_produces_drops'[OF dataflow_topo graph_summar subgraph_inv(2) dataplane_inv _ refl refl refl refl refl,
                where nid=0 and oputs=\<open>\<lambda>_. [(Inl d, t)]\<close> and drops=\<open>\<lambda>_. []\<close> and produs=\<open>[(1, t, 1)]\<close>])
              (use input_stream_inv in \<open>auto simp add: lxs timely_input_stream_def os'_def os_inv(1)
  LCons_Data(2) operator_state.defs produces_def filter_True enum_num1_def fun_eq_iff
  update_zmultiset_singleton(2)\<close>)
        moreover have \<open>SP = cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1, 1), Inr d, t))
  (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns' (1, 1)) @@- lxs') t))))
  |`| cUn (ts lxs') (snd |`| cset_from_list (chns' (1, 1)))))\<close> by (simp add: sets_inv(1) lxs
        chns'_def os_inv(1) operator_state.defs)
        moreover have \<open>timely_input_stream lxs' (mset (ocaps (os' 0) 1))\<close>
          using timely_input_stream_DataI input_stream_inv by (auto simp add: os_inv(1) os'_def
              LCons_Data(2) lxs operator_state.defs)
        ultimately show ?thesis unfolding R_def using * subgraph_inv os_inv(4) bufs_inv(2)
            sets_inv(4) by blast
      next
        case LCons_Drop
        have lxs: \<open>lxs = LCons (Drop t) lxs'\<close> using LCons_Drop(1) by (simp add: os_inv(1) operator_state.defs)
        moreover have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs'\<rparr>\<close>
          by (simp add: LCons_Drop(2) os'_def os_inv(1) drop_caps_def operator_state.defs fun_eq_iff)
        moreover have \<open>ty1_check os_input' (curry cbufs 0)\<close> using os_inv(3)
          by (simp add: ty1_check_def LCons_Drop(2) os_inv(1) operator_state.defs)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(1,5) os'_def LCons_Drop(2) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(1,6) os'_def LCons_Drop(2)
              operator_state.defs)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(1,7) os'_def LCons_Drop(2) operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
          by (simp add: subgraph_inv(1) bufs_inv(1) os_inv(1) os'_def LCons_Drop(2)
              inputs_at_target_def operator_state.defs BULK_BENQ_def fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_produces_drops'[OF dataflow_topo graph_summar subgraph_inv(2) dataplane_inv _ refl refl refl refl refl,
                where nid=0 and oputs=\<open>\<lambda>_. []\<close> and drops=\<open>\<lambda>_. [t]\<close> and produs=\<open>[]\<close>])
              (use input_stream_inv in \<open>auto simp add: lxs timely_input_stream_def os'_def os_inv(1,6)
  LCons_Drop(2) operator_state.defs drop_caps_def filter_True enum_num1_def fun_eq_iff
  update_zmultiset_singleton(2)\<close>)
        moreover have \<open>SP = cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1, 1), Inr d, t))
  (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1)) @@- lxs') t))))
  |`| cUn (ts lxs') (snd |`| cset_from_list (chns (1, 1)))))\<close>
          by (simp add: sets_inv(1) lxs os_inv(1) operator_state.defs, subst (1 2) coll_lshift)
            (use timely_input_stream_expires[OF input_stream_inv] in \<open>auto simp add: lxs if_splits\<close>)
        moreover have \<open>timely_input_stream lxs' (mset (ocaps (os' 0) 1))\<close>
          using timely_input_stream_DropI input_stream_inv by (auto simp add: os_inv(1) os'_def
              LCons_Drop(2) lxs drop_caps_def operator_state.defs)
        ultimately show ?thesis unfolding R_def using * subgraph_inv os_inv(4) bufs_inv(2)
            sets_inv(4) by blast
      next
        case LCons_Mint
        have lxs: \<open>lxs = LCons (Mint t) lxs'\<close> using LCons_Mint(1) by (simp add: os_inv(1) operator_state.defs)
        moreover have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs'\<rparr>\<close>
          by (simp add: LCons_Mint(2) os'_def os_inv(1) add_caps_def operator_state.defs fun_eq_iff)
        moreover have \<open>ty1_check os_input' (curry cbufs 0)\<close> using os_inv(3)
          by (simp add: ty1_check_def LCons_Mint(2) os_inv(1) operator_state.defs)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(1,5) os'_def LCons_Mint(2) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(1,6) os'_def LCons_Mint(2)
              operator_state.defs)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(1,7) os'_def LCons_Mint(2) operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
          by (simp add: subgraph_inv(1) bufs_inv(1) os_inv(1) os'_def LCons_Mint(2)
              inputs_at_target_def operator_state.defs BULK_BENQ_def fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_mints'[OF dataflow_topo graph_summar dataplane_inv,
                where m=1 and nid=0 and t=t])
              (use input_stream_inv in \<open>auto simp add: lxs timely_input_stream_def os'_def os_inv(1,6)
  LCons_Mint(2) operator_state.defs add_caps_def fun_eq_iff\<close>)
        moreover have \<open>SP = cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1, 1), Inr d, t))
  (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1)) @@- lxs') t))))
  |`| cUn (ts lxs') (snd |`| cset_from_list (chns (1, 1)))))\<close>
          by (simp add: sets_inv(1) lxs os_inv(1) operator_state.defs, subst (1 2) coll_lshift)
            (use timely_input_stream_expires[OF input_stream_inv] in \<open>auto simp add: lxs if_splits\<close>)
        moreover have \<open>timely_input_stream lxs' (mset (ocaps (os' 0) 1))\<close>
          using timely_input_stream_MintI input_stream_inv by (auto simp add: os_inv(1) os'_def
              LCons_Mint(2) lxs add_caps_def operator_state.defs)
        ultimately show ?thesis unfolding R_def using * subgraph_inv os_inv(4) bufs_inv(2)
            sets_inv(4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id (os_batch'\<lparr>front := front os_batch, initia := True\<rparr>))))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>initia os_batch\<close>
        and \<open>os_batch' |\<in>| batch_op_logic [1] f id os_batch (\<lambda>_. filter (\<lambda>t. \<not>frontier_less_equal (front os_batch 1) t) (ocaps os_batch 1))\<close>
      for os_batch' :: \<open>(1, 'd1 + 'd2, 'd1, 'd2, 't) operator_state_ty2\<close>
    proof -
      define caps where \<open>caps = (\<lambda>_ :: 1. filter (\<lambda>t. \<not>frontier_less_equal (front os_batch 1) t) (ocaps os_batch 1))\<close>
      define os_batch'' where \<open>os_batch'' = os_batch\<lparr>input := \<lambda>_. filter (\<lambda>(_, t). t \<notin> set (caps 1)) (input os_batch 1)\<rparr>\<close>
      define outs where \<open>outs = batch_op_outputs [1] (batch_op_batches f os_batch caps) (batch_op_ts os_batch caps)\<close>
      have outs_not_frontier_less_equal: \<open>\<forall>t \<in> time ` snd ` set outs. \<not>frontier_less_equal (front (os 1) 1) t\<close>
        by (simp add: outs_def caps_def batch_op_outputs_def batch_op_ts_def os_inv(2,8) operator_state.defs)
      define drops where \<open>drops = batch_op_drops [1] caps\<close>
      have os_batch': \<open>os_batch' = drop_caps (produces os_batch'' (map (\<lambda>(d, cap). (Inr d, cap)) outs)) drops\<close>
        using that(2) by (simp add: batch_op_logic_alt caps_def os_batch''_def os_inv(2)
            operator_state.defs outs_def drops_def split: if_splits)
      define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
      define chns' where \<open>chns' = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
      have chns_1_1: \<open>chns (1, 1) = input (os 1) 1 @ cbufs (1, 1) @ outpu (os 0) 1\<close>
        by (simp add: subgraph_inv(1) bufs_inv(1) BULK_BENQ_def inputs_at_target_def)
      have chns'_1_1: \<open>chns' (1, 1) = input (os' 1) 1 @ cbufs (1, 1) @ outpu (os 0) 1\<close>
        by (simp add: subgraph_inv(1) chns'_def BULK_BENQ_def inputs_at_target_def os'_def)
      define g where \<open>g = (\<lambda>t. cmset_of_list (map (\<lambda>d. ((1 :: 2, 1 :: 1), Inr d :: 'd1 + 'd2, t))
  (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1)) @@- lxs) t))))\<close>
      define h where \<open>h = (\<lambda>t. cmset_of_list (map (\<lambda>d. ((1 :: 2, 1 :: 1), Inr d :: 'd1 + 'd2, t))
  (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns' (1, 1)) @@- lxs) t))))\<close>
      define SP' where \<open>SP' = cmUnion (cmset_of_cset (h |`| cUn (ts lxs) (snd |`| cset_from_list (chns' (1, 1)))))\<close>
      define SO' where \<open>SO' = cmset_of_list (map (Pair (1 :: 2, 1 :: 1)) (outpu (os' 1) 1))\<close>
      have SO'_alt: \<open>SO' = SO + cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)\<close>
        by (simp add: SO'_def sets_inv(2) os'_def os_inv(2) os_batch' os_batch''_def
            operator_state.defs filter_True comp_def split_beta' cmset_of_list_append)
      define P where \<open>P = (\<lambda>t. frontier_less_equal (front (os 1) 1) t \<or> t \<notin> set (ocaps (os 1) 1))\<close>
      have g_h_cong: \<open>g t = h t\<close> if \<open>P t\<close> for t
      proof -
        have \<open>coll (llist_of (map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1)))) t
  = coll (llist_of (map (\<lambda>(d, t'). Data t' (projl d)) (chns' (1, 1)))) t\<close>
          by (simp add: chns_1_1 chns'_1_1 os_inv(2) os'_def os_batch' os_batch''_def
              operator_state.defs caps_def) (metis (mono_tags, lifting) that P_def prod.case_eq_if)
        then show ?thesis unfolding g_def h_def
          using coll_lshift[OF timely_input_stream_expires[OF input_stream_inv]] by force
      qed
      have SP_alt: \<open>SP = SP' + cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)\<close>
      proof (rule cmset_eqI)
        fix x :: \<open>(2 \<times> 1) \<times> ('d1 + 'd2) \<times> 't\<close>
        obtain nid p d t where x: \<open>x = ((nid, p), d, t)\<close> using prod.exhaust by metis
        show \<open>cmcount SP x = cmcount (SP' + cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)) x\<close>
        proof (cases \<open>nid = 1\<close>)
          case True
          show ?thesis
          proof (cases \<open>t |\<in>| cUn (ts lxs) (snd |`| cset_from_list (chns (1, 1)))\<close>)
            case t_cin: True
            have Ball_P: \<open>\<forall>t \<in> rcset (ts lxs) \<union> snd ` set ((outputs_at_target (summ sg) os >> cbufs) (1, 1)). P t\<close> unfolding P_def
            proof (intro ballI disjI1, erule UnE)
              fix t'
              assume \<open>t' \<in> rcset (ts lxs)\<close>
              have \<open>front (os 1) 1 \<le> ifrontier (summ sg) (-+-) (pt_tr sg) (Loc 1 (Trg 1))\<close>
                using order.trans dataplane_inv unfolding dataplane_tracker_inv_def front_inv_def
                  imp_front_inv_def  by blast
              moreover have \<open>frontier_less_equal \<dots> t'\<close>
              proof -
                have \<open>frontier_less_equal (frontier (to_zmset (ocaps (os 0) 1))) t'\<close>
                  using \<open>t' \<in> rcset (ts lxs)\<close> cin.rep_eq ts_lsetE
                    timely_input_stream_frontier_less_equal[OF input_stream_inv] by auto
                moreover have \<open>to_zmset (ocaps (os 0) 1) = c_pts (change_multiplicities (summ sg)
    (extract_progress 0 (nxt sg) (snd (obtain_progress (os 0)))
      @ extract_progress 1 (nxt sg) (snd (obtain_progress (os 1)))) (pt_tr sg))
  (Loc 0 (Src 1))\<close> using dataplane_inv unfolding dataplane_tracker_inv_def Src_caps_inv_def
                  c_pts_inv_def by force
                ultimately have \<open>frontier_less_equal (frontier (c_pts (change_multiplicities (summ sg)
  (extract_progress 0 (nxt sg) (snd (obtain_progress (os 0)))) (pt_tr sg)) (Loc 0 (Src 1)))) t'\<close>
                  by (simp add: c_pts_change_multiplicities subgraph_inv(1) zmset_filter_extract_progress_Src_consumes_diff)
                moreover have \<open>0 \<in>\<^sub>A graph.path_weight (summ sg) (Loc 0 (Src 1)) (Loc 1 (Trg 1))\<close>
                proof (rule path_weight_direct_0path[OF dataflow_topology.axioms(1)[OF dataflow_topo]])
                  have \<open>nxt sg (0, 1) = Some (1, 1)\<close> by (auto simp add: subgraph_inv graph_to_nxt_def
                        raw_summary_def antichain_from_list_singleton is_empty_antichain_iff
                        split: if_splits intro: find_Some_singleton)
                  then show \<open>0 \<in>\<^sub>A summ sg (Loc 0 (Src 1)) (Loc 1 (Trg 1))\<close> using graph_summar
                    unfolding graph_summar_nt_def by fast
                qed
                ultimately show ?thesis using dataflow_topology_from_tree.results_in_zero
                    frontier_less_equal_ifrontier_from_Src[OF dataflow_topo] dataplane_inv
                  unfolding dataplane_tracker_inv_def by metis
              qed
              ultimately show \<open>frontier_less_equal (front (os 1) 1) t'\<close>
                using frontier_less_equal_le_trans by blast
            next
              fix t'
              assume \<open>t' \<in> snd ` set ((outputs_at_target (summ sg) os >> cbufs) (1, 1))\<close>
              then show \<open>frontier_less_equal (front (os 1) 1) t'\<close> using dataplane_inv
                  frontier_less_equal_le_trans unfolding dataplane_tracker_inv_def front_inv_def
                  imp_front_inv_def chnls_imp_front_inv_def by meson
            qed
            have Ball_not_P: \<open>\<forall>t \<in> time ` snd ` set outs. \<not>P t\<close>
              by (fastforce simp add: outs_def batch_op_outputs_def batch_op_ts_def
                  batch_op_batches_def os_inv(2) operator_state.defs caps_def P_def)
            have cmcount_SP: \<open>cmcount SP x = cmcount (g t) x\<close> unfolding sets_inv(1) g_def[symmetric]
            proof (rule cmUnion_cmset_of_cset_single[OF _ ccontr])
              fix M
              assume \<open>M |\<in>| (g |`| cUn (ts lxs) (snd |`| cset_from_list (chns (1, 1))))\<close> \<open>M \<noteq> g t\<close>
                \<open>cmcount M x \<noteq> 0\<close>
              then have \<open>x \<in> cmset M\<close> \<open>\<exists>t'. M = g t' \<close>unfolding cmset_alt by blast+
              then show False using \<open>M \<noteq> g t\<close> by (fastforce simp add: g_def x \<open>nid = 1\<close>)
            qed (use t_cin in fast)
            show ?thesis
            proof (cases \<open>P t\<close>)
              case True
              have \<open>cmcount SP' x = cmcount (h t) x\<close> unfolding SP'_def
              proof (rule cmUnion_cmset_of_cset_single[OF _ ccontr])
                show \<open>h t |\<in>| (h |`| cUn (ts lxs) (snd |`| cset_from_list (chns' (1, 1))))\<close>
                  using t_cin \<open>P t\<close> by (fastforce simp add: bufs_inv(1) chns'_def BULK_BENQ_def
                      subgraph_inv(1) os'_def inputs_at_target_def os_batch' os_batch''_def
                      operator_state.defs os_inv(2) caps_def P_def)
              next
                fix M
                assume \<open>M |\<in>| (h |`| cUn (ts lxs) (snd |`| cset_from_list (chns' (1, 1))))\<close>
                  \<open>M \<noteq> h t\<close> \<open>cmcount M x \<noteq> 0\<close>
                then have \<open>x \<in> cmset M\<close> \<open>\<exists>t'. M = h t' \<close>unfolding cmset_alt by blast+
                then show False using \<open>M \<noteq> h t\<close> by (fastforce simp add: h_def x \<open>nid = 1\<close>)
              qed
              moreover have \<open>cmcount (cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)) x = 0\<close>
                using \<open>P t\<close> Ball_not_P by (auto simp add: zero_enat_def count_list_0_iff x \<open>nid = 1\<close>)
              ultimately show ?thesis unfolding cmcount_plus cmcount_SP g_h_cong[OF \<open>P t\<close>] by fastforce
            next
              case False
              have coll_t: \<open>coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns (1, 1)) @@- lxs) t
  = map (projl \<circ> fst) (filter (\<lambda>(_, t'). t' = t) (input (os 1) 1))\<close>
              proof -
                have \<open>filter (\<lambda>(_, t'). t' = t) (cbufs (1, 1)) = []\<close>
                  \<open>filter (\<lambda>(_, t'). t' = t) (outputs_at_target (summ sg) os (1, 1)) = []\<close>
                  using Ball_P \<open>\<not>P t\<close>  UnCI case_prodE filter_empty_conv img_snd
                  unfolding BULK_BENQ_def set_append by (smt (verit, best))+
                moreover have \<open>coll lxs t = []\<close> unfolding coll_def using Ball_P \<open>\<not>P t\<close>
                  by (subst lfilter_False) (force split: event.splits)+
                ultimately show ?thesis
                  by (simp add: coll_lshift[OF timely_input_stream_expires[OF input_stream_inv]]
                      bufs_inv(1) BULK_BENQ_def inputs_at_target_def)
              qed
              have \<open>cmcount SP' x = 0\<close> using \<open>\<not>P t\<close> Ball_P by (simp add: SP'_def chns'_def
                    BULK_BENQ_def subgraph_inv(1) os'_def inputs_at_target_def os_batch'
                    os_batch''_def operator_state.defs caps_def os_inv(2) x \<open>nid = 1\<close>
                    cmcount_cmUnion isum_eq_0_iff) (auto simp add: h_def zero_enat_def
                    count_list_0_iff P_def)
              moreover have \<open>cmcount (cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)) x = cmcount (g t) x\<close>
              proof -
                have \<open>cmcount (cmset_of_list (map (\<lambda>(d, cap). ((1, 1), Inr d, time cap)) outs)) x
  = enat (\<Sum>t' \<in> snd ` {(d, t') \<in> set (input (os 1) 1). t' \<in> set (caps 1)}. count_list
  (map (\<lambda>d. ((1, 1), Inr d, t')) (f (map (\<lambda>(d, _). projl d) (filter (\<lambda>(d, t''). t'' = t' \<and> t' \<in> set (caps 1)) (input (os 1) 1))))) x)\<close>
                  by (simp add: outs_def batch_op_outputs_def batch_op_batches_def batch_op_ts_def
                      os_inv(2) operator_state.defs map_concat comp_def count_list_concat split_def
                      flip: sum_code)
                also have \<open>\<dots> = enat (count_list (map (\<lambda>d. ((1, 1), Inr d, t))
  (f (map (\<lambda>(d, _). projl d)  (filter (\<lambda>(d, t''). t'' = t \<and> t \<in> set (caps 1)) (input (os 1) 1))))) x)\<close>
                  using t_cin Ball_P \<open>\<not>P t\<close> by (subst sum_eq_single[where a=t])
                    (auto simp add: caps_def os_inv(2) operator_state.defs bufs_inv(1) BULK_BENQ_def
                      inputs_at_target_def P_def image_def count_list_0_iff x)
                also have \<open>\<dots> = cmcount (g t) x\<close> using \<open>\<not>P t\<close> by (simp add: g_def coll_t comp_def
                      caps_def os_inv(2) operator_state.defs P_def fn_fst_conv)
                finally show ?thesis .
              qed
              ultimately show ?thesis unfolding cmcount_plus cmcount_SP by simp
            qed
          next
            case t_not_cin: False
            then have \<open>cmcount SP x = 0\<close> by (simp add: sets_inv(1) x cmcount_cmUnion isum_eq_0_iff)
                (auto simp add: zero_enat_def cmcount_cmset_of_cset)
            moreover have \<open>cmcount SP' x = 0\<close> using t_not_cin
              by (simp add: SP'_def h_def chns'_def bufs_inv(1) x cmcount_cmUnion isum_eq_0_iff)
                (auto simp add: zero_enat_def cmcount_cmset_of_cset BULK_BENQ_def subgraph_inv(1)
                  os'_def os_inv(2) os_batch' os_batch''_def operator_state.defs
                  inputs_at_target_def)
            ultimately show ?thesis using t_not_cin
              by (auto simp add: x zero_enat_def cmcount_plus count_list_0_iff BULK_BENQ_def
                  bufs_inv(1) inputs_at_target_def os_inv(2) operator_state.defs outs_def
                  batch_op_outputs_def batch_op_ts_def)
          qed
        next
          case False
          then have \<open>nid = 0\<close> using num2_neq(2) by fast
          then have \<open>cmcount SP x = 0\<close> \<open>cmcount SP' x = 0\<close>
            by (simp_all add: sets_inv(1) SP'_def h_def x cmcount_cmUnion isum_eq_0_iff cmset.set_map)
              (auto simp add: zero_enat_def count_list_0_iff)
          then show ?thesis
            by (clarsimp simp add: \<open>nid = 0\<close> x zero_enat_def count_list_0_iff cmcount_plus)
        qed
      qed
      have \<open>SO' + SP' = SO + SP\<close> by (simp add: SO'_alt SP_alt ac_simps)
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op sg (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f))))\<close>
          by (simp add: dataflow_tree_to_operator_def os_batch' os_batch''_def that(1) comp_def)
        moreover have \<open>(mset_spec_op (S + SO + SP) D::(2 \<times> 1, 2 \<times> 1, ('d1 + 'd2) \<times> 't) op) = mset_spec_op (S + SO' + SP') D\<close>
          by (simp add: \<open>SO' + SP' = SO + SP\<close> add.assoc)
        moreover have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os_inv(1) os'_def)
        moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os_inv(2) os'_def os_batch' os_batch''_def operator_state.defs)
        moreover have \<open>ty2_check os_batch' (curry cbufs 1)\<close> using os_inv(2-4)
          by (force simp add: ty2_check_def os'_def os_batch' os_batch''_def operator_state.defs)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(2,5) os'_def os_batch' os_batch''_def operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close>
          by (simp add: os_inv(6) os'_def)
        moreover have \<open>initia (os' 0)\<close>
          by (simp add: os_inv(7) os'_def)
        moreover have \<open>input_ocaps_inv (os' 1)\<close>
        proof -
          have \<open>filter (\<lambda>t. \<not>frontier_less_equal (front (os 1) 1) t) (ocaps (os 1) 1) \<noteq> []\<close>
            using that(2) by (simp add: os_inv(2) operator_state.defs batch_op_logic_alt split: if_splits)
          then show ?thesis using os_inv(8) by (clarsimp simp add: input_ocaps_inv_def os'_def
                os_inv(2,5) os_batch' os_batch''_def operator_state.defs drop_caps_def drops_def
                batch_op_drops_def) (fastforce simp add: raw_summary_def)
        qed
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_produces_drops'[OF dataflow_topo graph_summar subgraph_inv(2) dataplane_inv _ refl refl refl refl refl,
                where nid=1 and oputs=\<open>\<lambda>_ :: 1. map (\<lambda>(d, cap). (Inr d, time cap)) outs\<close>
                  and drops=\<open>\<lambda>_. map time drops\<close> and produs=\<open>map (\<lambda>(_, cap). (1, time cap, 1)) outs\<close>])
              (auto simp add: fun_eq_iff os'_def os_batch' os_batch''_def drop_caps_def produces_def
                operator_state.defs os_inv(2) filter_True comp_def split_beta enum_num1_def
                drops_def batch_op_drops_def image_image caps_def outs_def batch_op_outputs_def
                batch_op_ts_def batch_op_batches_def)
        moreover have \<open>SP' = cmUnion (cmset_of_cset (h |`| cUn (ts lxs) (snd |`| cset_from_list (chns' (1, 1)))))\<close>
          by (simp add: SP'_def)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO'). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          using sets_inv(3) outs_not_frontier_less_equal by (auto simp add: SO'_alt os'_def
              os_inv(2) os_batch' os_batch''_def operator_state.defs cmset_plus)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO' + SP'). \<exists>xs. cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) (S + SO' + SP')) = cmset_of_list (f xs)\<close>
          using sets_inv(4) by (simp add: \<open>SO' + SP' = SO + SP\<close> add.assoc)
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: input_stream_inv os'_def)
        ultimately show ?thesis unfolding R_def h_def cmset.set_map[symmetric] using subgraph_inv
            os_inv(3) bufs_inv(2) chns'_def SO'_def SP'_def by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op (sg\<lparr>pt_tr := change_multiplicities (summ sg) (extract_progress 1 (nxt sg) st) (pt_tr sg)\<rparr>) (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch')))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>(os_batch', st) = obtain_progress os_batch\<close>
      for st :: \<open>(1, 't) shared_state\<close>
        and os_batch' :: \<open>(1, 'd1 + 'd2, 'd1, 'd2, 't) operator_state_ty2\<close>
    proof -
      define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close> (is \<open>R (mset_op _ _ (dataflow_op ?sg' _)) _\<close>)
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op ?sg' (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f))))\<close>
          by (simp add: dataflow_tree_to_operator_def comp_def)
        moreover have \<open>summ ?sg' = antichain_from_list \<circ>\<circ> raw_summary\<close> by (simp add: subgraph_inv(1))
        moreover have \<open>nxt ?sg' = graph_to_nxt (summ ?sg')\<close> by (simp add: subgraph_inv(2))
        moreover have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os'_def os_inv(1))
        moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          using that by (simp add: os'_def os_inv(2) obtain_progress_def operator_state.defs)
        moreover have \<open>ty2_check os_batch' (curry cbufs 1)\<close> using os_inv(4) that
          by (simp add: ty2_check_def obtain_progress_def)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          using that by (simp add: os_inv(5) os'_def os_inv(2) obtain_progress_def operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(6) os'_def)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(7) os'_def)
        moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8) that
          by (simp add: input_ocaps_inv_def os'_def os_inv(2) obtain_progress_def operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ ?sg') os' >> cbufs >> inputs_at_target os'\<close>
          using that by (simp add: subgraph_inv(1) bufs_inv(1) BULK_BENQ_def os'_def os_inv(2)
              obtain_progress_def inputs_at_target_def operator_state.defs fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs ?sg'\<close>
          by (rule dataplane_tracker_inv_progress'[OF dataflow_topo graph_summar dataplane_inv, where nid=1])
            (use that in \<open>fastforce simp add: os'_def os_inv(2) obtain_progress_def operator_state.defs\<close>)+
        moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close> using that
          by (simp add: sets_inv(2) os'_def os_inv(2) obtain_progress_def operator_state.defs)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          using that by (simp add: sets_inv(3) os'_def os_inv(2) obtain_progress_def operator_state.defs)
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: input_stream_inv os'_def)
        ultimately show ?thesis unfolding R_def using os_inv(3) bufs_inv(2) sets_inv(1,4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op (sg\<lparr>pt_tr := change_multiplicities (summ sg) (extract_progress 0 (nxt sg) st) (pt_tr sg)\<rparr>) (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input')) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch)))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>(os_input', st) = obtain_progress os_input\<close>
      for st :: \<open>(1, 't) shared_state\<close>
        and os_input' :: \<open>(1, 'd1 + 'd2, 'd1, 't) input_state\<close>
    proof -
      define os' where \<open>os' = os(0 := operator_state.truncate os_input')\<close>
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close> (is \<open>R (mset_op _ _ (dataflow_op ?sg' _)) _\<close>)
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op ?sg' (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input') (batch_dt os_batch f))))\<close>
          by (simp add: dataflow_tree_to_operator_def comp_def)
        moreover have \<open>summ ?sg' = antichain_from_list \<circ>\<circ> raw_summary\<close> by (simp add: subgraph_inv(1))
        moreover have \<open>nxt ?sg' = graph_to_nxt (summ ?sg')\<close> by (simp add: subgraph_inv(2))
        moreover have \<open>os_input' = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          using that by (simp add: os'_def os_inv(1) obtain_progress_def operator_state.defs)
        moreover have \<open>os_batch = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os'_def os_inv(2))
        moreover have \<open>ty1_check os_input' (curry cbufs 0)\<close> using os_inv(3) that
          by (simp add: ty1_check_def obtain_progress_def)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          using that by (simp add: os_inv(5) os'_def os_inv(1) obtain_progress_def operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> using that by (simp add: os_inv(1,6) os'_def
              obtain_progress_def operator_state.defs)
        moreover have \<open>initia (os' 0)\<close> using that by (simp add: os_inv(1,7) os'_def
              obtain_progress_def operator_state.defs)
        moreover have \<open>input_ocaps_inv (os' 1)\<close> by (simp add: os_inv(8) os'_def)
        moreover have \<open>chns = outputs_at_target (summ ?sg') os' >> cbufs >> inputs_at_target os'\<close>
          using that by (simp add: subgraph_inv(1) bufs_inv(1) BULK_BENQ_def os'_def os_inv(1)
              obtain_progress_def inputs_at_target_def operator_state.defs fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs ?sg'\<close>
          by (rule dataplane_tracker_inv_progress'[OF dataflow_topo graph_summar dataplane_inv, where nid=0])
            (use that in \<open>fastforce simp add: os'_def os_inv(1) obtain_progress_def operator_state.defs\<close>)+
        moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close>
          by (simp add: sets_inv(2) os'_def)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          by (simp add: sets_inv(3) os'_def)
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close> using that
          by (simp add: input_stream_inv os'_def os_inv(1) obtain_progress_def operator_state.defs)
        ultimately show ?thesis unfolding R_def using os_inv(4) bufs_inv(2) sets_inv(1,4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op S D (dataflow_op (case propagate_all (summ sg) (pt_tr sg) of Some conf' \<Rightarrow> sg\<lparr>pt_tr := conf'\<rparr>) (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id (os_batch\<lparr>front := frontier \<circ> (\<lambda>p. c_imp (pt_tr (case propagate_all (summ sg) (pt_tr sg) of Some conf' \<Rightarrow> sg\<lparr>pt_tr := conf'\<rparr>)) (Loc 1 (Trg 1))), initia := True\<rparr>))))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
    proof -
      obtain c where c: \<open>propagate_all (summ sg) (pt_tr sg) = Some c\<close>
        using raw_summary_same_location propagate_all_terminates[OF dataflow_topo] dataplane_inv
        unfolding subgraph_inv(1) dataplane_tracker_inv_def propagation_inv_def by blast
      define sg' where \<open>sg' = sg\<lparr>pt_tr := c\<rparr>\<close>
      define os_batch' where \<open>os_batch' = os_batch\<lparr>front := \<lambda>_. frontier (c_imp (pt_tr sg') (Loc 1 (Trg 1))), initia := True\<rparr>\<close>
      define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof -
        have \<open>?op1' = mset_op S D (dataflow_op sg' (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f))))\<close>
          using c by (simp add: dataflow_tree_to_operator_def sg'_def os_batch'_def comp_def)
        moreover have \<open>summ sg' = antichain_from_list \<circ>\<circ> raw_summary\<close>
          \<open>nxt sg' = graph_to_nxt (summ sg')\<close> by (simp_all add: sg'_def subgraph_inv)
        moreover have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os'_def os_inv(1))
        moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>ty2_check os_batch' (curry cbufs 1)\<close> using os_inv(4)
          by (simp add: ty2_check_def os_batch'_def)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os'_def os_batch'_def os_inv(2,5) operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os'_def os_inv(6))
        moreover have \<open>initia (os' 0)\<close> by (simp add: os'_def os_inv(7))
        moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8)
          by (simp add: input_ocaps_inv_def os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>chns = outputs_at_target (summ sg') os' >> cbufs >> inputs_at_target os'\<close>
          by (simp add: subgraph_inv(1) bufs_inv(1) inputs_at_target_def BULK_BENQ_def sg'_def
              os'_def os_batch'_def os_inv(2) operator_state.defs fun_eq_iff)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg'\<close>
          by (subst dataplane_tracker_inv_clean[where os'=\<open>os(1 := (os 1)\<lparr>front := \<lambda>_. frontier (c_imp (pt_tr sg') (Loc 1 (Trg 1)))\<rparr>)\<close>],
              simp add: os'_def os_batch'_def os_inv(2) operator_state.defs)
            (rule dataplane_tracker_inv_front_update'[OF dataflow_topo graph_summar dataplane_inv reachable_locs c sg'_def, of _ 1],
              use c in \<open>simp add: sg'_def os'_def os_batch'_def os_inv(2) operator_state.defs comp_def\<close>)
        moreover have \<open>SO = cmset_of_list (map (Pair (1, 1)) (outpu (os' 1) 1))\<close>
          by (simp add: sets_inv(2) os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S + SO). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
        proof -
          have \<open>front (os 1) 1 \<le> ifrontier (summ sg) (-+-) (pt_tr sg) (Loc 1 (Trg 1))\<close>
            using order.trans dataplane_inv unfolding dataplane_tracker_inv_def front_inv_def
              imp_front_inv_def by blast
          also have \<open>\<dots> = frontier (c_imp c (Loc 1 (Trg 1)))\<close>
            using propagate_all_frontier_c_imp_correctness[OF c dataflow_topo reachable_locs]
              dataplane_inv unfolding dataplane_tracker_inv_def propagation_inv_def by metis
          also have \<open>\<dots> = front (os' 1) 1\<close> using c
            by (simp add: sg'_def os'_def os_batch'_def operator_state.defs)
          finally show ?thesis using sets_inv(3) frontier_less_equal_le_trans by blast
        qed
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: input_stream_inv os'_def)
        ultimately show ?thesis unfolding R_def using os_inv(3) bufs_inv(2) sets_inv(1,4) by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    moreover have \<open>\<exists>op2'. (step Tau)\<^sup>*\<^sup>* (mset_spec_op (S + SO + SP) D) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_op (cminsert ((1, 1), d, t) S) D (dataflow_op sg (map_op (case_sum id id) (case_sum id id) (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs)) (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input)) (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id (os_batch\<lparr>outpu := \<lambda>_. xs\<rparr>))))))) op2'\<close>
      (is \<open>\<exists>_. _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op1' _\<close>)
      if \<open>outpu os_batch 1 = (d, t) # xs\<close>
      for d :: \<open>'d1 + 'd2\<close>
        and t :: 't
        and xs :: \<open>(('d1 + 'd2) \<times> 't) buf\<close>
    proof -
      define os_batch' where \<open>os_batch' = os_batch\<lparr>outpu := \<lambda>_. xs\<rparr>\<close>
      define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
      define chns' where \<open>chns' = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
      have chns'_1_1: \<open>chns' (1, 1) = chns (1, 1)\<close> by (simp add: chns'_def subgraph_inv(1)
            bufs_inv(1) os'_def os_batch'_def os_inv(2) inputs_at_target_def operator_state.defs
            BULK_BENQ_def)
      define S' where \<open>S' = cminsert ((1, 1), d, t) S\<close>
      define SO' where \<open>SO' = cmset_of_list (map (Pair (1 :: 2, 1 :: 1)) (outpu (os' 1) 1))\<close>
      have d_t_SO: \<open>((1, 1), d, t) \<in> cmset SO\<close> using that by (simp add: sets_inv(2) image_def
            os_inv(2) operator_state.defs)
      have SO'_alt: \<open>SO' = cmremove1 ((1, 1), d, t) SO\<close> using that by (simp add: SO'_def sets_inv(2)
            os'_def os_batch'_def os_inv(2) operator_state.defs)
      have \<open>S' + SO' = S + SO\<close>
      proof -
        have \<open>S' + SO' = cminsert ((1, 1), d, t) S + cmremove1 ((1, 1), d, t) SO\<close>
          unfolding S'_def SO'_alt ..
        also have \<open>\<dots> = S + cminsert ((1, 1), d, t) (cmremove1 ((1, 1), d, t) SO)\<close>
          by (subst (1 2) cminsert_is_plus) (simp add: ac_simps)
        finally show ?thesis unfolding cminsert_cmremove1[OF d_t_SO] ..
      qed
      have \<open>R ?op1' (mset_spec_op (S + SO + SP) D)\<close>
      proof -
        have \<open>?op1' = mset_op S' D (dataflow_op sg (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f))))\<close>
          by (simp add: dataflow_tree_to_operator_def S'_def os_batch'_def comp_def)
        moreover have \<open>mset_spec_op (S + SO + SP) D = mset_spec_op (S' + SO' + SP) D\<close>
          by (simp add: \<open>S' + SO' = S + SO\<close>)
        moreover have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
          by (simp add: os'_def os_inv(1))
        moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
          by (simp add: os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>ty2_check os_batch' (curry cbufs 1)\<close> using os_inv(4) that
          by (simp add: ty2_check_def os_batch'_def)
        moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
          by (simp add: os_inv(2,5) os'_def os_batch'_def operator_state.defs)
        moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os_inv(6) os'_def)
        moreover have \<open>initia (os' 0)\<close> by (simp add: os_inv(7) os'_def)
        moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8) by (simp add: os_inv(2)
              input_ocaps_inv_def os'_def os_batch'_def operator_state.defs)
        moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
          by (rule dataplane_tracker_inv_update_outputs_outside[OF dataplane_inv _ _ graph_summar,
                where nid=1 and xs=xs]) (auto simp add: os'_def os_batch'_def os_inv(2)
                operator_state.defs subgraph_inv(1) raw_summary_def)
        moreover have \<open>SP = cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list
  (map (\<lambda>d. ((1, 1), Inr d, t)) (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns' (1, 1)) @@- lxs) t))))
  |`| cUn (ts lxs) (snd |`| cset_from_list (chns' (1, 1)))))\<close> by (simp add: sets_inv(1) chns'_1_1)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S' + SO'). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
          by (simp add: \<open>S' + SO' = S + SO\<close> sets_inv(3) os'_def os_batch'_def os_inv(2) operator_state.defs)
        moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S' + SO' + SP). \<exists>xs.
  cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) (S' + SO' + SP)) = cmset_of_list (f xs)\<close>
          by (simp add: \<open>S' + SO' = S + SO\<close> sets_inv(4))
        moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
          by (simp add: input_stream_inv os'_def)
            (* Why is unfolding cmset.set_map[symmetric] \<open>needed\<close> for blast to succeed? *)
        ultimately show ?thesis unfolding R_def cmset.set_map[symmetric] using subgraph_inv
            os_inv(3) chns'_def bufs_inv(2) SO'_def by blast
      qed
      then show ?thesis using bisim_refl wbisim_refl wb_upto_b_base by blast
    qed
    note * = calculation this
    show ?thesis unfolding R_def[symmetric] wsim_def by (intro allI impI,
          sim_cases intros: *[unfolded comp_def]
          defs: dataflow_tree_to_operator_def batch_op_num1 ooo_input_op_def
          elims: step_mset_op_elim step_dataflow_op_elim step_map_op_elim
          step_comp_op_elim step_builder_op_elim
          simps: ran_comp_wire comp_def)
  qed
next
  case SIM2
  note subgraph_inv = SIM2(1,2)
  note os_inv = SIM2(3-10)
  note bufs_inv = SIM2(11,12)
  note dataplane_inv = SIM2(13)
  note sets_inv = SIM2(14-17)
  note input_stream_inv = SIM2(18)
  have dataflow_topo: \<open>dataflow_topology (summ sg) (-+-)\<close> unfolding subgraph_inv(1)
    using dataflow_topology_raw_summary .
  have graph_summar: \<open>graph_summar_nt (summ sg) (nxt sg) os\<close> using subgraph_inv(1) os_inv(5)
      graph_summar_nt[OF _ _ _ subgraph_inv(2)] dataflow_tree_to_graph_to_raw_summary by metis
  have reachable_locs: \<open>reachable_locations (summ sg) = UNIV\<close> unfolding subgraph_inv(1)
    using reachable_locations_raw_summary .
  then show ?case (is \<open>wsim ((~) OO \<U> ?R OO (\<approx>)) _ _\<close>)
  proof -
    define R where \<open>R = ?R\<close>
    show ?thesis
    proof -
      have \<open>\<exists>op2'. wstep (Out (nid, 1) (d, t)) (mset_op S D (dataflow_op sg (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch f))))) op2' \<and> ((~) OO \<U> R OO (\<approx>)) (mset_spec_op (S + SO + SP) (cminsert ((nid, 1), d, t) D)) op2'\<close>
        (is \<open>\<exists>_. wstep _ ?op1 _ \<and> ((~) OO \<U> R OO (\<approx>)) ?op2' _\<close>)
        if nid_d_t: \<open>((nid, 1), d, t) \<in> cmset (S + SO + SP - D)\<close>
        for nid :: \<open>2\<close>
          and d :: \<open>'d1 + 'd2\<close>
          and t :: 't
      proof cases
        assume \<open>((nid, 1), d, t) \<in> cmset (S + SO - D)\<close>
        define os_batch' where \<open>os_batch' = os_batch\<lparr>outpu := \<lambda>_. []\<rparr>\<close>
        define os' where \<open>os' = os(1 := operator_state.truncate os_batch')\<close>
        define S' where \<open>S' = S + cmset_of_list (map (Pair (1, 1)) (outpu (os 1) 1))\<close>
        define SO' where \<open>SO' = cmset_of_list (map (Pair (1 :: 2, 1 :: 1)) (outpu (os' 1) 1))\<close>
        have \<open>S' + SO' = S + SO\<close> by (simp add: S'_def SO'_def sets_inv(2) os'_def os_batch'_def
              operator_state.defs)
        define D' where \<open>D' = cminsert ((nid, 1), d, t) D\<close>
        have \<open>(step Tau)\<^sup>*\<^sup>* ?op1 (mset_op S' D (dataflow_op sg
  (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f)))))\<close>
        proof -
          have \<open>steps (map (Out (Some 1) \<circ> Inr) (outpu (os 1) 1)) (batch_op [1] f id os_batch) (batch_op [1] f id os_batch')\<close>
            unfolding batch_op_def notifier_op_def by (rule steps_builder_op_Write_Some;
                simp add: os_batch'_def os_inv(2) operator_state.defs comp_def)
          then have \<open>steps (map (Out (Inr (1, 1))) (map Inr (outpu (os 1) 1)))
  (map_op (case_option (Inl (1 :: 2)) (\<lambda>_. Inr (1 :: 2, 1 :: 1))) (case_option (Inl (1 :: 2)) (\<lambda>_. Inr (1 :: 2, 1 :: 1))) (batch_op [1] f id os_batch))
  (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch'))\<close>
            by auto
          then have \<open>steps (map (Out (Inr (Inr (1, 1)) :: (2 + 2 \<times> 1) + 2 + 2 \<times> 1) \<circ> Inr) (outpu (os 1) 1))
  (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs))
    (map_op (case_option (Inl (0 :: 2)) (\<lambda>_. Inr (0 :: 2, 1 :: 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input))
    (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch)))
  (comp_op comp_wire (case_sum (\<lambda>_. []) (map Inr \<circ> cbufs))
    (map_op (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (case_option (Inl 0) (\<lambda>_. Inr (0, 1))) (ooo_input_op {|1|} os_input))
    (map_op (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (case_option (Inl 1) (\<lambda>_. Inr (1, 1))) (batch_op [1] f id os_batch')))\<close>
            by - (rule steps_comp_op_R_Out[where xs=\<open>map Inr (outpu (os 1) 1)\<close>]; auto)
          then have \<open>steps (map (Out (Inr (1, 1)) \<circ> Inr) (outpu (os 1) 1))
  (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch f)))
  (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f)))\<close>
            by (simp add: dataflow_tree_to_operator_def)
              (rule steps_map_op[OF refl, where xs=\<open>map (Out (Inr (Inr (1, 1))) \<circ> Inr) (outpu (os 1) 1)\<close>];
                simp add: comp_def)
          then show ?thesis
            by - (rule relpowp_imp_rtranclp[OF step_mset_op_steps_Out_intro[where p=\<open>(1, 1)\<close> and xs=\<open>outpu (os 1) 1\<close>],
                  OF steps_Tau_dataflow_op_steps_Out_intro refl]; simp add: S'_def comp_def add.commute)
        qed
        moreover have \<open>step (Out (nid, 1) (d, t)) \<dots> (mset_op S' D' (dataflow_op sg
  (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input) (batch_dt os_batch' f)))))\<close>
          using \<open>((nid, 1), d, t) \<in> cmset (S + SO - D)\<close> unfolding S'_def sets_inv(2) D'_def by auto
        ultimately have \<open>wstep (Out (nid, 1) (d, t)) ?op1 \<dots>\<close>
          by - (rule wstep_trans(1)[rotated], assumption, simp)
        moreover have \<open>R \<dots> ?op2'\<close>
        proof -
          have \<open>os_input = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs\<rparr>\<close>
            by (simp add: os_inv(1) os'_def)
          moreover have \<open>os_batch' = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
            by (simp add: os_batch'_def os'_def os_inv(2) operator_state.defs)
          moreover have \<open>ty2_check os_batch' (curry cbufs 1)\<close> using os_inv(4)
            by (simp add: ty2_check_def os_batch'_def)
          moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
            by (simp add: os'_def os_batch'_def os_inv(2,5) operator_state.defs)
          moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> by (simp add: os'_def os_inv(6))
          moreover have \<open>initia (os' 0)\<close> by (simp add: os'_def os_inv(7))
          moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8)
            by (simp add: input_ocaps_inv_def os'_def os_batch'_def os_inv(2) operator_state.defs)
          moreover have \<open>chns = outputs_at_target (summ sg) os' >> cbufs >> inputs_at_target os'\<close>
            by (auto simp add: subgraph_inv(1) bufs_inv(1) os'_def os_batch'_def os_inv(2)
                operator_state.defs inputs_at_target_def)
          moreover have \<open>dataplane_tracker_inv os' cbufs sg\<close>
            by (rule dataplane_tracker_inv_update_outputs_outside[OF dataplane_inv _ _ graph_summar,
                  where nid=1 and xs=Nil]) (auto simp add: os'_def os_batch'_def os_inv(2)
                  operator_state.defs subgraph_inv(1) raw_summary_def)
          moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S' + SO'). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
            by (simp add: \<open>S' + SO' = S + SO\<close> os'_def os_batch'_def os_inv(2) operator_state.defs
                sets_inv(3))
          moreover have \<open>timely_input_stream lxs (mset (ocaps (os' 0) 1))\<close>
            by (simp add: input_stream_inv os'_def)
          ultimately show ?thesis using subgraph_inv os_inv(3) bufs_inv(2) sets_inv(1,4)
            unfolding R_def SO'_def D'_def \<open>S' + SO' = S + SO\<close>[symmetric] by blast
        qed
        ultimately show ?thesis using bisim_refl wbisim_refl wb_upto_b_sym[OF wb_upto_b_base] by blast
      next
        assume \<open>((nid, 1), d, t) \<notin> cmset (S + SO - D)\<close>
        obtain n where n: \<open>enat n \<le> llength lxs\<close>
          \<open>\<not>frontier_less_equal (frontier (zmset_of (mset (ocaps (os 0) 1)
  + event.time `# filter_mset is_Mint (mset (ltaken n lxs))
  - event.time `# filter_mset is_Drop (mset (ltaken n lxs))))) t\<close>
          \<open>\<And>d. Data t d \<in> lset lxs \<Longrightarrow> Data t d \<in> set (ltaken n lxs)\<close>
          \<open>map data (filter (\<lambda>e. is_Data e \<and> event.time e = t) (ltaken n lxs)) = coll lxs t\<close>
          using timely_input_stream_take_until_below_frontier[OF input_stream_inv] by blast
        define lxs' where \<open>lxs' = ldropn n lxs\<close>
        define os_input1 where \<open>os_input1 = os_input\<lparr>es := \<lambda>_. lxs',
      ocaps := \<lambda>_. ocaps_updates (ocaps (os 0) 1) (ltaken n lxs),
      inter := inter (os 0) @ map (\<lambda>e. case e of Drop t \<Rightarrow> (1, t, -1) | Mint t \<Rightarrow> (1, t, 1)) (filter (Not \<circ> is_Data) (ltaken n lxs)),
      produ := produ (os 0) @ map (\<lambda>e. (1, event.time e, 1)) (filter is_Data (ltaken n lxs)),
      outpu := \<lambda>_. outpu (os 0) 1 @ map (\<lambda>e. case e of Data t d \<Rightarrow> (Inl d, t)) (filter is_Data (ltaken n lxs))\<rparr>\<close>
        define os_input2 where \<open>os_input2 = os_input1\<lparr>outpu := \<lambda>_. []\<rparr>\<close>
        define cbufs1 where \<open>cbufs1 = cbufs((1, 1) := cbufs (1, 1) @ outpu os_input1 1)\<close>
        define os_batch1 where \<open>os_batch1 = CONSUMES 1 (cbufs1 (1, 1)) os_batch\<close>
        define cbufs2 where \<open>cbufs2 = cbufs((1, 1) := [])\<close>
        obtain os_input3 st_input where os_input3_st_input: \<open>(os_input3, st_input) = obtain_progress os_input2\<close>
          using prod.exhaust by metis
        define sg1 where \<open>sg1 = sg\<lparr>pt_tr := change_multiplicities (summ sg) (extract_progress 0 (nxt sg) st_input) (pt_tr sg)\<rparr>\<close>
        obtain os_batch2 st_batch where os_batch2_st_batch:\<open>(os_batch2, st_batch) = obtain_progress os_batch1\<close>
          using prod.exhaust by metis
        define sg2 where \<open>sg2 = sg1\<lparr>pt_tr := change_multiplicities (summ sg) (extract_progress 0 (nxt sg) st_batch) (pt_tr sg1)\<rparr>\<close>
        obtain c where c: \<open>propagate_all (summ sg) (pt_tr sg2) = Some c\<close> sorry
        define sg3 where \<open>sg3 = sg2\<lparr>pt_tr := c\<rparr>\<close>
        define F where \<open>F = frontier (c_imp c (Loc 1 (Trg 1)))\<close>
        define os_batch3 where \<open>os_batch3 = os_batch2\<lparr>front := \<lambda>_. F, initia := True\<rparr>\<close>
        define caps where \<open>caps = (\<lambda>_ :: 1. filter (\<lambda>t. \<not>frontier_less_equal F t) (ocaps os_batch3 1))\<close>
        have \<open>caps 1 \<noteq> []\<close> unfolding caps_def
        proof (intro filter_not_emptyI bexI)
          have \<open>F = frontier (zmset_of (mset (ocaps (os 0) 1)
  + event.time `# filter_mset is_Mint (mset (ltaken n lxs))
  - event.time `# filter_mset is_Drop (mset (ltaken n lxs))))\<close> sorry
          then show \<open>\<not>frontier_less_equal F t\<close> using n(2) by fast
        next
          have \<open>t \<in> snd ` snd ` cmset SP\<close> using nid_d_t add.commute img_snd
              in_cmset_plus_minus[OF _ \<open>((nid, 1), d, t) \<notin> cmset (S + SO - D)\<close>] by metis
          then consider (in_chns) \<open>t \<in> snd ` set (chns (1, 1))\<close>
            | (in_lxs) d' where \<open>Data t d' \<in> lset lxs\<close> by (auto simp add: sets_inv cmset_plus
                cmset_cmUnion image_Un image_UN image_image is_Data_def)
          then show \<open>t \<in> set (ocaps os_batch3 1)\<close>
          proof cases
            case in_chns
            then show ?thesis using os_batch2_st_batch os_inv(8) by (simp add: subgraph_inv(1)
                  bufs_inv(1) BULK_BENQ_def inputs_at_target_def) (auto simp add: os_batch3_def
                  obtain_progress_def os_batch1_def os_input1_def os_inv(1,2,5) input_ocaps_inv_def
                  operator_state.defs cbufs1_def raw_summary_def)
          next
            case in_lxs
            show ?thesis using os_batch2_st_batch n(3)[OF in_lxs] by (auto simp add: os_batch3_def
                  obtain_progress_def os_batch1_def os_input1_def os_inv(1,2,5) operator_state.defs
                  cbufs1_def raw_summary_def)
          qed
        qed
        define outs where \<open>outs = batch_op_outputs [1] (batch_op_batches f os_batch3 caps) (batch_op_ts os_batch3 caps)\<close>
        have outs_not_frontier_less_equal: \<open>\<forall>t \<in> time ` snd ` set outs. \<not>frontier_less_equal F t\<close>
          by (simp add: outs_def caps_def batch_op_outputs_def batch_op_ts_def os_inv(2,8) operator_state.defs)
        define drops where \<open>drops = batch_op_drops [1] caps\<close>
        define os_batch4 where \<open>os_batch4 = drop_caps (produces
  (os_batch3\<lparr>input := \<lambda>_. filter (\<lambda>(_, t). t \<notin> set (caps 1)) (input os_batch3 1)\<rparr>)
  (map (\<lambda>(d, cap). (Inr d, cap)) outs)) drops\<close>
        have os_batch4_in_logic: \<open>os_batch4 |\<in>| batch_op_logic [1] f id os_batch3 caps\<close>
          using \<open>caps 1 \<noteq> []\<close> os_batch2_st_batch by (simp add: os_batch1_def obtain_progress_def
              os_batch3_def os_batch4_def os_inv(2) operator_state.defs batch_op_logic_alt drops_def
              outs_def)
        define os_batch5 where \<open>os_batch5 = os_batch4\<lparr>outpu := \<lambda>_. []\<rparr>\<close>
        define os' where \<open>os' = os(0 := operator_state.truncate os_input3, 1 := operator_state.truncate os_batch5)\<close>
        define chns' where \<open>chns' = outputs_at_target (summ sg3) os' >> cbufs2 >> inputs_at_target os'\<close>
        define S' where \<open>S' = S + cmset_of_list (map (Pair (1, 1)) (outpu os_batch4 1))\<close>
        define SO' where \<open>SO' = cmset_of_list (map (Pair (1 :: 2, 1 :: 1)) (outpu (os' 1) 1))\<close>
        define SP' where \<open>SP' = cmUnion (cmset_of_cset
  ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1 :: 2, 1 :: 1), Inr d :: 'd1 + 'd2, t)) (f (coll (map (\<lambda>(d, t'). Data t' (projl d)) (chns' (1, 1)) @@- lxs') t))))
  |`| cUn (ts lxs') (snd |`| cset_from_list (chns' (1, 1)))))\<close>
        have \<open>S' + SO' + SP' = S + SO + SP\<close> sorry
        define D' where \<open>D' = cminsert ((nid, 1), d, t) D\<close>
          \<comment> \<open>The input operator processes events in the input stream until there are no more
events with timestamp \<^term>\<open>t\<close>.\<close>
        note rtranclp_trans[trans]
        have \<open>(step Tau)\<^sup>*\<^sup>* ?op1 (mset_op S D (dataflow_op sg
  (dataflow_tree_to_operator cbufs (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input1) (batch_dt os_batch f)))))\<close>
          sorry
            \<comment> \<open>The content of the output buffer of the input operator is moved to the composition
buffer.\<close>
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S D (dataflow_op sg
  (dataflow_tree_to_operator cbufs1 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input2) (batch_dt os_batch f)))))\<close>
          sorry
            \<comment> \<open>The batch operator consumes everything in the composition buffer.\<close>
            (* Why is using also instead of moreover very slow? *)
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S D (dataflow_op sg
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input2) (batch_dt os_batch1 f)))))\<close>
          sorry
            \<comment> \<open>The input operator reports progress.\<close>
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S D (dataflow_op sg1
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch1 f)))))\<close>
          sorry
            \<comment> \<open>The batch operator reports progress.\<close>
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S D (dataflow_op sg2
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch2 f)))))\<close>
          sorry
            \<comment> \<open>The progress information is propagated and the batch operator receives the
up-to-date frontier.\<close>
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S D (dataflow_op sg3
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch3 f)))))\<close>
          sorry
            \<comment> \<open>The batch operator applies its logic to compute, in particular, the batches for
timestamp \<^term>\<open>t\<close>.\<close>
        also have \<open>step Tau \<dots> (mset_op S D (dataflow_op sg3
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch4 f)))))\<close>
          sorry
            \<comment> \<open>The content of the output buffer of the batch operator is moved to the countable
multiset.\<close>
        also have \<open>(step Tau)\<^sup>*\<^sup>* \<dots> (mset_op S' D (dataflow_op sg3
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch5 f)))))\<close>
          sorry
            \<comment> \<open>The \<open>mset_op\<close> wrapper makes the visible output.\<close>
        also have \<open>step (Out (nid, 1) (d, t)) \<dots> (mset_op S' D' (dataflow_op sg3
  (dataflow_tree_to_operator cbufs2 (Comp [(0, 1) \<mapsto> (0, 1)] (input_dt os_input3) (batch_dt os_batch5 f)))))\<close>
          sorry
        finally have \<open>wstep (Out (nid, 1) (d, t)) ?op1 \<dots>\<close> .
            \<comment> \<open>The resulting operator is in the relation \<^term>\<open>R\<close> with \<^term>\<open>?op2'\<close>.\<close>
        moreover have \<open>R \<dots> ?op2'\<close>
        proof -
          have \<open>summ sg3 = antichain_from_list \<circ>\<circ> raw_summary\<close> \<open>nxt sg3 = graph_to_nxt (summ sg3)\<close>
            by (simp_all add: sg3_def sg2_def sg1_def subgraph_inv)
          moreover have \<open>os_input3 = operator_state.extend (os' 0) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, es = \<lambda>_. lxs'\<rparr>\<close>
            using os_input3_st_input by (simp add: obtain_progress_def os_input2_def os_input1_def
                os'_def os_inv(1) operator_state.defs)
          moreover have \<open>os_batch5 = operator_state.extend (os' 1) \<lparr>en1 = Inl, de1 = projl, is_en1 = isl, en2 = Inr, de2 = projr, is_en2 = isr\<rparr>\<close>
            using os_batch2_st_batch by (simp add: os_batch5_def os_batch4_def os_batch3_def
                obtain_progress_def os_batch1_def os'_def os_inv(2) operator_state.defs)
          moreover have \<open>ty1_check os_input3 (curry cbufs2 0)\<close> using os_inv(3) os_input3_st_input
            by (simp add: ty1_check_def obtain_progress_def os_input2_def os_input1_def cbufs2_def)
          moreover have \<open>ty2_check os_batch5 (curry cbufs2 1)\<close> using os_inv(3,4) os_batch2_st_batch
            by (auto simp add: ty1_check_def ty2_check_def os_batch5_def os_batch4_def os_batch3_def
                obtain_progress_def os_batch1_def cbufs2_def cbufs1_def os_input1_def os_inv(1,2)
                operator_state.defs input_CONSUMES split: event.splits)
          moreover have \<open>\<forall>n. intsum (os' n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
            using os_input3_st_input os_batch2_st_batch by (simp add: os'_def obtain_progress_def
                os_input2_def os_input1_def os_batch5_def os_batch4_def os_batch3_def os_batch1_def
                os_inv(1,2,5) operator_state.defs)
          moreover have \<open>input (os' 0) = (\<lambda>_. [])\<close> using os_input3_st_input by (simp add: os'_def
                obtain_progress_def os_input2_def os_input1_def os_inv(1,6) operator_state.defs)
          moreover have \<open>initia (os' 0)\<close> using os_input3_st_input by (simp add: os'_def
                obtain_progress_def os_input2_def os_input1_def os_inv(1,7) operator_state.defs)
          moreover have \<open>input_ocaps_inv (os' 1)\<close> using os_inv(8) os_batch2_st_batch
            apply (auto simp add: input_ocaps_inv_def os'_def os_batch5_def os_batch4_def os_batch3_def
            obtain_progress_def os_batch1_def os_inv(2,5) operator_state.defs input_CONSUMES
            raw_summary_def produces_def drop_caps_def cbufs1_def os_input1_def comp_def filter_True)
            sorry
          moreover have \<open>cbufs2 (0, 1) = []\<close> by (simp add: cbufs2_def bufs_inv(2))
          moreover have \<open>dataplane_tracker_inv os' cbufs2 sg3\<close>
          proof -
            let ?mints = \<open>map event.time (filter is_Mint (ltaken n lxs))\<close>
            let ?oputs = \<open>\<lambda>_ :: 1. map (\<lambda>e. case e of Data t d \<Rightarrow> (Inl d :: 'd1 + 'd2, t)) (filter is_Data (ltaken n lxs))\<close>
            let ?drops = \<open>\<lambda>_ :: 1. map event.time (filter is_Drop (ltaken n lxs))\<close>
            let ?produs = \<open>map (\<lambda>e. (1 :: 1, event.time e, 1 :: int)) (filter is_Data (ltaken n lxs))\<close>
            have \<open>\<forall>t \<in> set ?mints. \<exists>t' \<in> set (ocaps (os 0) 1). t' \<le> t\<close>
            proof
              fix t
              assume \<open>t \<in> set ?mints\<close>
              then have \<open>Mint t \<in> lset lxs\<close> using setltakenD by fastforce
              then show \<open>\<exists>t' \<in> set (ocaps (os 0) 1). t' \<le> t\<close> using Mint_in_Stream_le_Mint_in_C
                  input_stream_inv unfolding timely_input_stream_def by fastforce
            qed
            then have \<open>dataplane_tracker_inv
  (os(0 := (os 0)\<lparr>ocaps := \<lambda>_. ocaps (os 0) 1 @ ?mints, inter := inter (os 0) @ map (\<lambda>t. (1, t, 1)) ?mints\<rparr>))
  cbufs sg\<close> (is \<open>dataplane_tracker_inv ?os _ _\<close>)
              using dataplane_tracker_inv_mints_many[OF dataflow_topo dataplane_inv graph_summar,
                  where nid=0 and xs=\<open>map event.time (filter is_Mint (ltaken n lxs))\<close>]
              by (simp add: comp_def)
            moreover have \<open>graph_summar_nt (summ sg) (nxt sg) ?os\<close> using graph_summar
              by (simp add: graph_summar_nt_def)
            moreover have \<open>mset (?drops 1) \<subseteq># mset (ocaps (?os 0) 1)\<close>
              using timely_input_stream_drops_subseteq_C_mints[OF input_stream_inv] by simp
            moreover have \<open>\<forall>(_, t, m) \<in> set ?produs. 0 < m \<and> t \<in> set (ocaps (?os 0) 1)\<close>
            proof
              fix x
              assume \<open>x \<in> set ?produs\<close>
              then obtain t d where \<open>x = (1, t, 1)\<close> \<open>Data t d \<in> set (ltaken n lxs)\<close>
                by (auto simp add: is_Data_def)
              then show \<open>case x of (_, t, m) \<Rightarrow> 0 < m \<and> t \<in> set (ocaps (?os 0) 1)\<close>
                using timely_input_stream_Data_in_C_in[OF _ input_stream_inv] by force
            qed
            moreover have \<open>snd ` set (?oputs 1) \<subseteq> set (ocaps (?os 0) 1)\<close>
            proof
              fix t
              assume \<open>t \<in> snd ` set (?oputs 1)\<close>
              then obtain d where \<open>Data t d \<in> set (ltaken n lxs)\<close> by (auto simp add: is_Data_def)
              then show \<open>t \<in> set (ocaps (?os 0) 1)\<close>
                using timely_input_stream_Data_in_C_in[OF _ input_stream_inv] by auto
            qed
            moreover have \<open>to_zmset (map snd (?oputs 1)) = zmset (map snd ?produs)\<close>
              by (auto simp add: comp_def intro: arg_cong[where f=to_zmset] split: event.splits)
            ultimately have \<open>dataplane_tracker_inv
  (?os(0 := (?os 0)\<lparr>outpu := \<lambda>_. outpu os_input1 1,
    ocaps := \<lambda>_. list_diff (ocaps (?os 0) 1) (?drops 1),
    input := \<lambda>_. filter (\<lambda>(_, t). t \<notin> set (?drops 1)) (input (os 0) 1),
    produ := produ os_input1,
    inter := inter (?os 0) @ map (\<lambda>t. (1, t, -1)) (?drops 1)\<rparr>))
  cbufs sg\<close> (is \<open>dataplane_tracker_inv ?os' _ _\<close>)
              by - (rule dataplane_tracker_inv_produces_drops'[OF dataflow_topo _ subgraph_inv(2) _ _ refl refl refl refl refl,
                    where nid=0 and oputs=\<open>?oputs\<close> and drops=\<open>?drops\<close> and produs=\<open>?produs\<close>], assumption;
                    auto simp add: enum_num1_def subset_mset.add_increasing2 filter_True os_input1_def)
            moreover have \<open>mset (ocaps (?os' 0) 1) = mset (ocaps os_input1 1)\<close>
              apply (simp add: os_input1_def)
              apply (subst mset_ocaps_updates[where lxs=lxs'])
                using input_stream_inv ltaken_ldropn_decomp lappend_llist_of unfolding lxs'_def apply metis
                apply simp
              sorry
            moreover have \<open>mset (inter (?os' 0)) = mset (inter os_input1)\<close> sorry
            ultimately have \<open>dataplane_tracker_inv (os(0 := operator_state.truncate os_input1)) cbufs sg\<close>
              by - (subst dataplane_tracker_inv_cong[where os'=\<open>?os'\<close>];
                  simp add: os_input1_def os_inv(1) operator_state.defs comp_def)
              (*
                apply (simp add: comp_def os_input1_def operator_state.defs)
                apply (simp_all add: os_input1_def os_inv(1) operator_state.defs comp_def fun_eq_iff)
                apply (subst  mset_ocaps_updates[where lxs=lxs'])
                using input_stream_inv ltaken_ldropn_decomp lappend_llist_of unfolding lxs'_def apply metis
                apply simp
                sorry
              apply simp
              done*)
            show ?thesis sorry
          qed
          moreover have \<open>\<forall>t \<in> snd ` snd ` cmset (S' + SO'). \<not>frontier_less_equal (front (os' 1) 1) t\<close>
            sorry
          moreover have \<open>timely_input_stream lxs' (mset (ocaps (os' 0) 1))\<close>
            sorry
          ultimately show ?thesis using chns'_def SP'_def SO'_def  sets_inv(4) unfolding R_def
              \<open>S' + SO' + SP' = S + SO + SP\<close>[symmetric] D'_def by blast
        qed
        ultimately show ?thesis using bisim_refl wbisim_refl wb_upto_b_sym[OF wb_upto_b_base] by blast
      qed
      then show ?thesis unfolding R_def[symmetric] wsim_def by (clarsimp elim!: step_mset_spec_op_elim)
    qed
  qed
qed

section \<open>Correctness\<close>

abbreviation \<open>init_sg \<equiv> init_subgraph (antichain_from_list oo raw_summary)\<close>

(* TODO: Move. *)
lemma cfilter_cimage:
  \<open>cfilter P (f |`| X) = (f |`| cfilter (P \<circ> f) X)\<close>
  by auto

lemma correctness_aux:
  fixes lxs :: \<open>('t :: {order_ccompare,canonically_ordered_monoid_add,ordered_ab_semigroup_monoid_add_imp_le,bots}, 'd1) event llist\<close>
  assumes \<open>timely_input_stream lxs (mset bots)\<close>
  shows \<open>mset_op cmempty cmempty (dataflow_op init_sg (G_op f
  (init_input_state default_internal_summary (\<lambda>_. lxs))
  (init_operator_state_ty2 default_internal_summary) (\<lambda>_. [])))
  \<approx> mset_spec_op (cmempty + cmempty + cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d :: 'd2. ((1, 1), Inr d, t))
    (f (coll ((map (\<lambda>(d :: 'd1 + 'd2, t). Data t (projl d)) (inputs_at_target init_op_states (1 :: 2, 1 :: 1))) @@- lxs) t))))
  |`| (cUn (ts lxs) (cset_from_list (map (snd :: ('d1 + 'd2) \<times> 't \<Rightarrow> 't) (inputs_at_target init_op_states (1 :: 2, 1 :: 1)))))))) cmempty\<close>
  (is \<open>_ \<approx> mset_spec_op ?M _\<close>)
proof (rule correctness_gen)
  show \<open>\<forall>n. intsum (init_op_states n) = (\<lambda>p1 p2. raw_summary (Loc n (Trg p1)) (Loc n (Src p2)))\<close>
    using loc_2_1_cases by (auto simp add: default_internal_summary_def raw_summary_def)
next
   show \<open>dataplane_tracker_inv (init_op_states :: 2 \<Rightarrow> (1, 'd1 + 'd2, 't) operator_state) (\<lambda>_. []) init_sg\<close>
    unfolding init_subgraph_def using dataplane_tracker_inv_init_op_state[OF dataflow_topology_raw_summary]
      raw_summary_same_location reachable_locations_raw_summary by fast
next
  show \<open>\<forall>t \<in> snd ` snd ` cmset ?M. \<exists>xs. cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) ?M) = cmset_of_list (f xs)\<close>
  proof
    fix t
    assume \<open>t \<in> snd ` snd ` cmset ?M\<close>
    then have \<open>t |\<in>| ts lxs\<close> by (fastforce simp add: cmset_cmUnion inputs_at_target_def)
    have \<open>cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) ?M)
  = cmUnion (cmimage (\<lambda>N. cmimage (\<lambda>(_, (d, _)). projr d) (cmfilter (\<lambda>(_, _, t'). t' = t) N))
  (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1 :: 2, 1 :: 1), Inr d :: 'd1 + 'd2, t)) (f (coll lxs t)))) |`| ts lxs)))\<close>
      (is \<open>_ = cmUnion (cmimage ?g (cmset_of_cset (?h |`| _)))\<close>) by (simp add: cmfilter_cmUnion
          cmimage_cmUnion cmset.map_comp comp_def inputs_at_target_def split_def)
    moreover have \<open>\<dots> = cmset_of_list (f (coll lxs t))\<close>
    proof (rule cmset_eqI, subst cmUnion_cmimage_cmset_of_cset_single[OF _ ccontr])
      fix d N
      assume \<open>N |\<in>| (?h |`| ts lxs)\<close> \<open>N \<noteq> ?h t\<close> \<open>cmcount (?g N) d \<noteq> 0\<close>
      moreover from this obtain t' where \<open>N = ?h t'\<close> by blast
      ultimately show False using zero_enat_def by (simp add: cmfilter_cmset_of_list filter_map
            comp_def filter_const isum_eq_0_iff split: if_splits)
    qed (use \<open>t |\<in>| ts lxs\<close> in \<open>simp_all add: cmfilter_cmset_of_list comp_def filter_True cmimage_cmset_of_list\<close>)
    ultimately show \<open>\<exists>xs. cmimage (projr \<circ> fst \<circ> snd) (cmfilter (\<lambda>(_, _, t'). t' = t) ?M)
  = cmset_of_list (f xs)\<close> by auto
  qed
qed (auto simp add: init_subgraph_def ty1_check_def ty2_check_def input_ocaps_inv_def inputs_at_target_def operator_state.defs assms)

lemmas tscomp_op_wire_eq_num1 = tscomp_op_wire_eq[where p=\<open>_ :: 1\<close>, simplified]

lemma dataflow_tree_to_graph_to_raw_summary_tscomp2[simp]:
  \<open>dataflow_tree_to_graph (Comp (\<lambda>(nid, _). if nid = 0 then Some (0, 1) else None)
  (Logic op1 default_internal_summary) (Logic op2 default_internal_summary)) = raw_summary\<close>
  unfolding tscomp_op_wire_eq_num1 by (rule dataflow_tree_to_graph_to_raw_summary)

lemma correctness:
  fixes lxs :: \<open>('t :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, order_ccompare, bots}, 'd1) event llist\<close>
  assumes \<open>timely_input_stream lxs (mset bots)\<close>
  shows \<open>mset_op cmempty cmempty (compiled_batch_op (\<lambda>_. lxs) f)
  \<approx> mset_spec_op (cmUnion (cmset_of_cset ((\<lambda>t. cmset_of_list (map (\<lambda>d. ((1, 1), Inr d, t)) (f (coll lxs t)))) |`| ts lxs))) cmempty\<close>
  using correctness_aux[OF assms] by (auto simp add: compile_dataflow_def inputs_at_target_def)

lemma soundness:
  fixes t :: \<open>'t :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, order_ccompare, bots}\<close>
  assumes \<open>timely_input_stream lxs (mset bots)\<close> \<open>VOut p (Inr d, t) \<in> lset vios\<close>
    \<open>wtraced (compiled_batch_op (\<lambda>_. lxs) f) vios\<close> \<open>\<forall>vio \<in> lset vios. \<not>is_VInp vio\<close>
  shows \<open>d \<in> set (f (coll lxs t))\<close>
  using mset_op_soundness[OF correctness[OF assms(1)] assms(2-)] by (auto simp add: cmset_cmUnion)

lemma completeness:
  fixes t :: \<open>'t :: {canonically_ordered_monoid_add, ordered_ab_semigroup_monoid_add_imp_le, order_ccompare, bots}\<close>
  assumes \<open>timely_input_stream lxs (mset bots)\<close> \<open>t |\<in>| ts lxs\<close> \<open>d \<in> set (f (coll lxs t))\<close>
  shows \<open>\<exists>vios. VOut (1, 1) (Inr d, t) \<in> lset vios \<and> wtraced (compiled_batch_op (\<lambda>_. lxs) f) vios\<close>
  using mset_op_completeness[OF correctness[OF assms(1)], of \<open>(1, 1)\<close> \<open>(Inr d, t)\<close> f] assms(2-)
  by - (drule meta_spec, drule meta_mp, fastforce simp add: cmset_cmUnion, blast)

end
