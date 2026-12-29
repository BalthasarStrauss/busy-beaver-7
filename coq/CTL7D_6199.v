(* CTL7D_6199.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6199) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_00 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RG_1LE0RD_0LE1LF_0RA0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD0LG_1RE0LD_0RE1RF_0LA0RC_1LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_02 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RF0LE_---0LD_1RG0RE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LF0RE_---0RD_1LG0LE_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_03 : ~halts (TM_from_str "1RB1RC_1LB1LA_0RD0RC_0RE0LB_1LF0LA_0LG1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_0LD0LC_0LE0RB_1RF0RA_0RG1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RB1LD_0LE0LF_1RA---_1LF0LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LB1RD_0RE0RF_1LA---_1RF0RG_0LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_05 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_06 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF1LG_1RA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF1RG_1LA0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_07 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD0RC_0RE1LG_1LF1RF_0LF1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD0LC_0LE1RG_1RF1LF_0RF1RB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_08 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_1LC0RE_1LD0RD_1LG0LC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_1RC0LE_1RD0LD_1RG0RC_0RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_09 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA---_0RE0RD_1RF0LF_1LF0LG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA---_0LE0LD_1LF0RF_1RF0RG_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_10 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LC1RB_1LF1RA_0RB0RE_1LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0RC1LB_1RF1LA_0LB0LE_1RD1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0LF_1LD1LA_0RB0RE_1LG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0RF_1RD1RA_0LB0LE_1RG1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6199_12 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD---_1LE1RA_0RA0LF_0LE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1LD---_1RE1LA_0LA0RF_0RE0RG_1RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6199_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LB1LD_0LE1LF_0RF1RC_1RA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1RB1RD_0RE1RF_0LF1LC_1LA---_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
