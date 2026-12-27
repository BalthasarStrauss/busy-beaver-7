(* CTL7D_5176.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5176) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5176_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LB1RD_0RE1RA_1RF0RB_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RB1LD_0LE1LA_1LF0LB_0RA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LF0LD_0LE1RC_1RA0LF_0RE1LC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RF0RD_0RE1LC_1LA0RF_0LE1RC_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_02 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RD1LA_1LD1LE_1RF0RA_---0RD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LD1RA_1RD1RE_1LF0LA_---0LD_1RF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_0RE1LF_1LF1RC_1LB0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA0RD_0LE1RF_1RF1LC_1RB0LC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RG1LD_0RE---_1LA1LF_1LB0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LG1RD_0LE---_1RA1RF_1RB0RF_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LE0RG_1RB0LE_0RA---_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0RD_1RE0LG_1LB0RE_0LA---_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_06 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD0LC_1RE0LB_---0RF_1RC1RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_1RD0RC_1LE0RB_---0LF_1LC1LA_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LF0LE_1LA1LD_1RB0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_0RF0RE_1RA1RD_1LB0RF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_08 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RB_1LE0LD_1RB0LC_---0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LB_1RE0RD_1LB0RC_---0LA_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5176_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LE1LF_0RA0LD_1LD0LB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD---_0RE1RF_0LA0RD_1RD0RB_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
