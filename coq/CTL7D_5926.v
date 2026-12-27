(* CTL7D_5926.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5926) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RE1LE_0RF0LF_1RB0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LE1RE_0LF0RF_1LB0RG_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_0LF0LC_1RC0RA_0RG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LE_0RF0RC_1LC0LA_0LG1RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_02 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD---_0RF1LE_1RF0LD_0RG1RA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD---_0LF1RE_1LF0RD_0LG1LA_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RF_0LG0LE_0LD1RB_1LC0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LF_0RG0RE_0RD1LB_1RC0LC_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_1RD1LF_1LE1RA_0RC0LE_1RD0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1LD1RF_1RE1LA_0LC0RE_1LD0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RA_0LE1LD_0RB1LE_1LB0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LA_0RE1RD_0LB1RE_1RB0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_06 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RD1LC_1RA1LA_1RD0LF_0RE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0LD1RC_1LA1RA_1LD0RF_0LE1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5926_07 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD0RA_0LE1RB_1LF1RF_1RE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_0LD0LA_0RE1LB_1RF1LF_1LE1RA_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_08 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LA_1LE0LF_1LE1LF_1RA1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RA_1RE0RF_1RE1RF_1LA1RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_09 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LB1RD_---1RE_1LB0RE_0RA1LF_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RB1LD_---1LE_1RB0LE_0LA1RF_1RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_1RE1RG_0RF1LE_---1RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_1LE1LG_0LF1RE_---1LA_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE0LG_0LE0RF_1RA---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE0RG_0RE0LF_1LA---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5926_12 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE---_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LE_0RG1LC_1LF0LB_1RC---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RE_0LG1RC_1RF0RB_1LC---_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5926_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RD_0LF1LE_0RC0LC_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LD_0RF1RE_0LC0RC_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
