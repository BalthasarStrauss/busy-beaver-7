(* CTL7D_045.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 45) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0LG_1RA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0RG_1LA0LD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0LG_1RA1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0RG_1LA1RB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA0RD_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA0LD_1LA1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LA_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RA_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA0LD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA0LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA1RB_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA1RB_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA1RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_0LA1LG_1RA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_0RA1RG_1LA1RG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_1RD0LA_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_1LD0RA_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD---_1LE0LB_1RG1LA_1RA1RE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD---_1RE0RB_1LG1RA_1LA1LE_0RD1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RB_1LE0LG_1LA0LE_0RA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LB_1RE0RG_1RA0RE_0LA0LA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_1RE0LA_0LE1LD_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LA_1LE0RA_0RE1RD_0LG---_1LC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_1LE1RA_0LA0RA_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_1RE1LA_0RA0LA_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_15 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1LA_0LE1RG_1LA1LE_0RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD1RA_0RE1LG_1RA1RE_0LB0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_16 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD---_0LE0RD_1LF1LA_1LE1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0LD---_0RE0LD_1RF1RA_1RE1RD_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE0RD_1LA0LF_0RD---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE0LD_1RA0RF_0LD---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE0RD_1LA1LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE0LD_1RA1RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_19 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_1LA1LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_1RA1RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_20 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RG_0LE1LB_0LA0RF_1RC---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LG_0RE1RB_0RA0LF_1LC---_1LF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_21 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG0RF_1RB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG0LF_1LB0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_22 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG0RF_1RB0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG0LF_1LB0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_23 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_1RG0RF_1RB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_1LG0LF_1LB0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_045_24 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA1RG_0RG0RF_1RB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA1LG_0LG0LF_1LB0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
