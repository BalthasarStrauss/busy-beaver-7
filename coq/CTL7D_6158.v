(* CTL7D_6158.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6158) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RA0LD_1LE1LA_0RD0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_0LA0RD_1RE1RA_0LD0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_01 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD1RA_1RA1LE_---0LF_0RG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD1LA_1LA1RE_---0RF_0LG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_02 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RE_1LD1LA_1LE0RF_---0RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1LE_1RD1RA_1RE0LF_---0LG_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD0RC_0RE0LG_1LF---_0LF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LD0LC_0LE0RG_1RF---_0RF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD1LG_0RB0LE_0RE1LF_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD1RG_0LB0RE_0LE1RF_1RC0RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_05 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0LG_0RB0LE_0LG0RF_1RA---_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_1RD0RG_0LB0RE_0RG0LF_1LA---_0RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_06 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RG_0LA1LF_0LD---_1LB0LC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD0LG_0RA1RF_0RD---_1RB0RC_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LF0LD_1RA0LG_0RC1RA_0LG---_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RF0RD_1LA0RG_0LC1LA_0RG---_1RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_08 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RB_0LE0RC_1LG1LF_1RC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LB_0RE0LC_1RG1RF_1LC---_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6158_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RB_0LB0LE_1RA1LE_1RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LB_0RB0RE_1LA1RE_1LG0LA_1LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6158_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_1RE0LD_1RF0RE_1RA---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_1LE0RD_1LF0LE_1LA---_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
