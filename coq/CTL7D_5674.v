(* CTL7D_5674.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5674) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5674_00 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD0LC_0LE1LC_0RG0RF_1LD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0RD0RC_0RE1RC_0LG0LF_1RD1LA_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_01 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RE1RE_1LA1RE_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LE1LE_1RA1LE_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_02 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_0RA0RE_0RG0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_0LA0LE_0LG0LF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1LG1RE_0RA0RC_0RD---_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1RG1LE_0LA0LC_0LD---_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LA1LD_0RB1LE_---0RA_1LG1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RA1RD_0LB1RE_---0LA_1RG1LA_0LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1RA0RE_1LF1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1LA0LE_1RF1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_07 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LC1LD_0LE0LE_0RA1LE_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RC1RD_0RE0RE_0LA1RE_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_08 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD1RA_1RE0LG_0LB0RB_---0LD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD1LA_1LE0RG_0RB0LB_---0RD_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE0LD_0RB1LD_---0RF_1RE1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LE0RD_0LB1RD_---0LF_1LE1RG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD1RC_1RF1LE_0RF1LB_0RA0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD1LC_1LF1RE_0LF1RB_0LA0LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RB0LA_---1RF_1RA0LD_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF1RD_0LB0RA_---1LF_1LA0RD_0RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_12 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LB_---1RA_0RA0RF_0RD1LB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RB_---1LA_0LA0LF_0LD1RB_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_13 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RD_1LE0LD_1LF0LG_0RA1LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0LD_1RE0RD_1RF0RG_0LA1RD_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5674_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RB_0LG0RB_1LF1RA_0RD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LB_0RG0LB_1RF1LA_0LD0RF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
