(* CTL7D_008.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 8) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_00 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_0LE1RA_1RG0LF_1LE0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_0RE1LA_1LG0RF_1RE0RE_1LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RF_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_008_02 : ~halts (TM_from_str "1RB0RD_1LC0LD_---1RA_1LE1RA_1RF1LF_0RB0RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_---1LA_1RE1LA_1LF1RF_0LB0LG_1LD0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RG_0LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LG_0RG1LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_04 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF0LD_0RB0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF0RD_0LB0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_05 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RA_0RC0LE_1RA0LF_0LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LA_0LC0RE_1LA0RF_0RG0RD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_06 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD1LC_0RE1LE_1LB0RF_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1RD1RC_0LE1RE_1RB0LF_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LE1RE_1LF0LD_0RG0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RE1LE_1RF0RD_0LG0RE_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LC_0LF1RG_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RC_0RF1LG_1LA---_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_008_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE1LD_1LA0LE_0LD1LF_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE1RD_1RA0RE_0RD1RF_0LA0RG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
