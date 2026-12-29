(* CTL7D_6308.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6308) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_00 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_1RD1LF_0RB0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_1LD1RF_0LB0LF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LF1RE_0RG1LF_0RB0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RF1LE_0LG1RF_0LB0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_02 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_0RG1LF_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_0LG1RF_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_1RC1RA_1LF0RE_1LG1RB_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_---1RA_1LC1LA_1RF0LE_1RG1LB_0RF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_04 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LF1LD_1RE1RA_1LC0RE_1LB1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_1RF1RD_1LE1LA_1RC0LE_1RB1LD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RD0LC_0LB0RA_1LF0RF_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LD0RC_0RB0LA_1RF0LF_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LA1LD_0RB0LE_1RC1LG_0RD---_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RA1RD_0LB0RE_1LC1RG_0LD---_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6308_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_0LA1LE_0RF0LB_1RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_0RA1RE_0LF0RB_1LA0LD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
