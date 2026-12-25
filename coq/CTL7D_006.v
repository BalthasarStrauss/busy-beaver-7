(* CTL7D_006.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1RC1LA_1LA0LA_1LF0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1LC1RA_1RA0RA_1RF0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_02 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LG_1LE1LG_1RA0RG_1LG1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RG_1RE1RG_1LA0LG_1RG1RF_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_03 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1LF_1LE1LG_1LB0LD_0RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1RF_1RE1RG_1RB0RD_0LA1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LD_0RD1RB_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RD_0LD1LB_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_1RA1RE_0RD1RG_0LA0LE_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_1LA1LE_0LD1LG_0RA0RE_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_006_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE---_1LB0LC_1LE1LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1RE---_1RB0RC_1RE1RD_0LF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LE1LD_1LC1LB_1RF---_0RA0RF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_0RE1RD_1RC1RB_1LF---_0LA0LF_1RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1RE1LA_0LF0RB_1LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1LE1RA_0RF0LB_1RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_09 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF1RD_1LF0RE_0RF0RE_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RF1LD_1RF0LE_0LF0LE_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
