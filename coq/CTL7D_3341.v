(* CTL7D_3341.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3341) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_00 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_01 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE1RG_1RA1LC_1LE0LC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE1LG_1LA1RC_1RE0RC_1LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RA_1RA1LE_0LF1LB_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LA_1LA1RE_0RF1RB_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0LA_1RE1LE_1RF0LD_0RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0RA_1LE1RE_1LF0RD_0LA0RE_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RA_0LE0LD_1RE0RB_1LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LA_0RE0RD_1LE0LB_1RD1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LE0RD_1LD1LF_1LA0LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RE0LD_1RD1RF_1RA0RD_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_07 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RC_0LG1LE_1LA0LF_1RB---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LC_0RG1RE_1RA0RF_1LB---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LD_0LE1LC_1RF0LD_0RE1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD1RD_0RE1RC_1LF0RD_0LE1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3341_09 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1LF_0RE0LD_1LB1RA_---0LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1RF_0LE0RD_1RB1LA_---0RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
