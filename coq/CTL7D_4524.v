(* CTL7D_4524.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4524) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LE_1LC1LB_---1LF_1RA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RE_1RC1RB_---1RF_1LA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_0RE1RC_1LA0LB_1RD1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_0LE1LC_1RA0RB_1LD1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4524_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_1LE1RD_1RA0LA_---0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LC_1RE1LD_1LA0RA_---0RG_0RA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_03 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LE_1LC1RG_0LE0LA_1LB0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RE_1RC1LG_0RE0RA_1RB0RF_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_04 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE---_0RE1RF_1LA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---0RD_1LE---_0LE1LF_1RA0RC_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_05 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD1LA_0RE1LB_1RF---_1RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_0LD1RA_0LE1RB_1LF---_1LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_06 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RF_1RB0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LF_1LB0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_07 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RG_0LD1RE_1LF0LF_0LA1LE_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LG_0RD1LE_1RF0RF_0RA1RE_0LG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_08 : ~halts (TM_from_str "1RB1RC_0LC0LD_---1LD_1RD0RE_0LF0RA_1LF1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_---1RD_1LD0LE_0RF0LA_1RF1RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_09 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RA_0RC1LE_1LF0LD_1LB0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD1LA_0LC1RE_1RF0RD_1RB0LF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_10 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_1LB1LE_1LF0LD_1RG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_1RB1RE_1RF0RD_1LG0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_11 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LF1RA_1LE0LC_0LE1LB_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0RF1LA_1RE0RC_0RE1RB_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_12 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LA1LD_0RE0LD_1LF0RG_0LB1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RA1RD_0LE0RD_1RF0LG_0RB1LA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_13 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD1RA_0RC0LD_1RF0RE_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD1LA_0LC0RD_1LF0LE_1RG1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_14 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RG1LD_1RE1LE_0RA0LB_0RB1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LG1RD_1LE1RE_0LA0RB_0LB1LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_15 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG1LA_0RD1RE_0LA0LC_1LE---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RG1RA_0LD1LE_0RA0RC_1RE---_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4524_16 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LF0LD_1RE---_0RE0RB_0RG0LA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1RF0RD_1LE---_0LE0LB_0LG0RA_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
