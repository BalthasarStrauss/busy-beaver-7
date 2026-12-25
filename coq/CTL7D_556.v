(* CTL7D_556.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 556) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_00 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_0LA0LE_1RF0LF_0RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_0RA0RE_1LF0RF_0LC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_01 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_02 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_1RF0RG_1RD0RA_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_1LF0LG_1LD0LA_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_03 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_1RF0RG_1RD0RA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_1LF0LG_1LD0LA_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_04 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC1LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC1RG_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_05 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LG_1RF0RA_1LC1LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RG_1LF0LA_1RC1RE_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_06 : ~halts (TM_from_str "1RB0RC_0LC---_0LF1LD_0RE0RF_1LC0LD_1RG0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RF1RD_0LE0LF_1RC0RD_1LG0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_07 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1LD_0LE1LD_1RF0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LD1RD_0RE1RD_1LF0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_08 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LD_0LE0RE_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RD_0RE0LE_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_09 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1RC_1RA1LE_0LF1LG_0LB0LF_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1LC_1LA1RE_0RF1RG_0RB0RF_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_10 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_1RE1LF_1LF1RA_0LG1LD_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RF1LD_1LE1RF_1RF1LA_0RG1RD_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_11 : ~halts (TM_from_str "1RB0RC_0LC---_1LG1RD_1RE1LF_1RF1RA_0LG1LD_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RG1LD_1LE1RF_1LF1LA_0RG1RD_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_12 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1RC_1RE0LG_0RF0LE_1RG1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1LC_1LE0RG_0LF0RE_1LG1LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_0LE1LC_0RB0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_0RE1RC_0LB0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_15 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_0LE1LD_0RB0LF_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_0RE1RD_0LB0RF_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_16 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE1RD_1LE---_1RA0LF_1RG0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LE1LD_1RE---_1LA0RF_1LG0RG_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_17 : ~halts (TM_from_str "1RB0RC_0LC0LB_0RD1RD_1RE0LG_1LF0RF_1RA1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_0LD1LD_1LE0RG_1RF0LF_1LA1RB_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_18 : ~halts (TM_from_str "1RB0RC_0LC0LB_1LD1RC_1RA1RE_---1RF_1RG0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1RD1LC_1LA1LE_---1LF_1LG0LD_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_19 : ~halts (TM_from_str "1RB0RC_0LC0LB_1LG0RD_1RE0RB_1LF0LE_---0LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1RG0LD_1LE0LB_1RF0RE_---0RB_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_20 : ~halts (TM_from_str "1RB0RC_0LC0LB_1LG1RD_1RE1RD_1RF0RG_1LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1RG1LD_1LE1LD_1LF0LG_1RB1RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_21 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RE1LD_0LB1LB_0RF0RA_1RA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1LE1RD_0RB1RB_0LF0LA_1LA1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_22 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RE1LD_1RD1LB_0RF0RA_1RA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1LE1RD_1LD1RB_0LF0LA_1LA1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_23 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LF1RD_1RE---_0RB1RA_1RE1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RC_1RF1LD_1LE---_0LB1LA_1LE1RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_556_24 : ~halts (TM_from_str "1RB0RC_0LC0LE_0LD1LB_1RA1LE_1LF0RD_0LG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_0RD1RB_1LA1RE_1RF0LD_0RG1RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
