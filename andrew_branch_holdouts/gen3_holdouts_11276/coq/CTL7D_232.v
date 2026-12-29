(* CTL7D_232.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 232) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0LG1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0RG1RC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0LG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0RG1RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0RG1RC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0LG1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0RG1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_17 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_21 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_22 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_23 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_24 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_0LG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
