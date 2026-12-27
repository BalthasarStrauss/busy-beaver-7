(* CTL7D_4485.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4485) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0LC_0RD0RE_0RF---_1LG0LB_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0RC_0LD0LE_0LF---_1RG0RB_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_01 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0RD_1RE0LF_---1RC_0RC1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0LD_1LE0RF_---1LC_0LC1RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_02 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LC0LD_0LG1LE_1LF0RA_1RA---_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RC0RD_0RG1RE_1RF0LA_1LA---_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4485_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RG_0LE1LD_1RA0LC_0RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LG_0RE1RD_1LA0RC_0LA0LE_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_04 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1LE_0RB0LE_1RF1LA_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1RE_0LB0RE_1LF1RA_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0RF_1RE0RD_0LB0LE_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0LF_1LE0LD_0RB0RE_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_06 : ~halts (TM_from_str "1RB1LG_0RC0LG_1RD0RA_1LE---_1RA0LF_0LE1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_1LD0LA_1RE---_1LA0RF_0RE1RF_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_07 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1RB0LE_0LA1LE_1RG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_1RD0LF_1LB0RE_0RA1RE_1LG0RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_08 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1RB0LE_0LA1LE_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1LB0RE_0RA1RE_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_09 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LC_1RA0RE_1RF---_1LG1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RC_1LA0LE_1LF---_1RG1RB_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_10 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1RC_1LE1RA_0LA1LF_0RC0LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LD1LC_1RE1LA_0RA1RF_0LC0RG_0LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_11 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_1LF0RA_0RE1RC_1LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_1RF0LA_0LE1LC_1RG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD0RF_1LA1LE_0RA0LC_1RG---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RD0LF_1RA1RE_0LA0RC_1LG---_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_13 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1RE_0LD1LE_1RA0LG_1LG0RD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0LD1LE_0RD1RE_1LA0RG_1RG0LD_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4485_14 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LF0LD_1RE---_1LE1LC_0RA0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RF0RD_1LE---_1RE1RC_0LA0RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
