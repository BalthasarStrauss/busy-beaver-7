(* CTL7D_234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1RG1RC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1LG1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1RG1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1LG1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1RG1RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_17 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_21 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_22 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_23 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_234_24 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
