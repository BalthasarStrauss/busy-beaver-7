(* CTL7D_4661.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4661) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1RA1LE_---1LD_1RA1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1LA1RE_---1RD_1LA1RG_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_01 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_1LA1RE_1RF1RD_0LA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_1RA1LE_1LF1LD_0RA---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1LB_0RF0LG_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE1RB_0LF0RG_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LD_1RA1RF_0RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0RD_1LA1LF_0LA0LC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LB0LD_1RD1RE_1RF0RA_1LB0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RB0RD_1LD1LE_1LF0LA_1RB0LF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE1RD_1RB1RC_0RF0LE_1RD1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE1LD_1LB1LC_0LF0RE_1LD1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LC_1RD0RE_1LF1RA_1LB---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RC_1LD0LE_1RF1LA_1RB---_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_08 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RG1LE_0LD1LF_1LC0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LG1RE_0RD1RF_1RC0RD_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4661_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RC_0RF0LE_1LF0LB_0RB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LC_0LF0RE_1RF0RB_0LB0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
