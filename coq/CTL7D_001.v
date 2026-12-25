(* CTL7D_001.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_00 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LB_1RD0RE_1RF0RA_1LB0RF_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LD1RB_1LD0LE_1LF0LA_1RB0LF_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_01 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LE_1RE0LF_1LC1LB_1RG1RA_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RE_1LE0RF_1RC1RB_1LG1LA_0RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LB_0RF0LD_1LG1RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RB_0LF0RD_1RG1LA_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_03 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RE_1LE0RD_0LF0RB_1LG0LA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LE_1RE0LD_0RF0LB_1RG0RA_1LE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_04 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LC_0RE---_1RF1LE_1LB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RC_0LE---_1LF1RE_1RB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1RD_0RD0RE_1LF0LC_0LF1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD1LD_0LD0LE_1RF0RC_0RF1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_001_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LC_0RF1RE_1LG0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 4 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC1LB_1RF0RD_0RA0RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC1RB_1LF0LD_0LA0LG_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE0LC_1RA1LF_0RG1RB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RE0RC_1LA1RF_0LG1LB_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LG1RD_0RE0LC_1LF0LG_0LF0RB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RG1LD_0LE0RC_1RF0RG_0RF0LB_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
