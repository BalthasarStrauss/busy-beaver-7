(* CTL7D_6082.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6082) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_00 : ~halts (TM_from_str "1RB1RG_0RC1LG_0RD0LA_1LE1RD_0LF1LC_1LC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RG_0LD0RA_1RE1LD_0RF1RC_1RC---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_01 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_0RE1LB_0RF1RD_0RA1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_0LE1RB_0LF1LD_0LA1LE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RG1LD_0RE1LB_1LF1RE_---1LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LG1RD_0LE1RB_1RF1LE_---1RC_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_04 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RG1LD_0RE1LB_1LF1RE_---1LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LG1RD_0LE1RB_1RF1LE_---1RC_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_05 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE1LD_0LB1LG_0LF---_1RF0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0RE1RD_0RB1RG_0RF---_1LF0RG_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6082_06 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE1LA_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD1LF_0LE1LB_1RF---_0RA0LC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0RD1RF_0RE1RB_1LF---_0LA0RC_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0LA_0RE0LD_1RA0LF_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0RA_0LE0RD_1LA0RF_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RF_0RG0RB_0LC1LC_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LF_0LG0LB_0RC1RC_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6082_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RD_0RB1LE_---1LF_0LG0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LD_0LB1RE_---1RF_0RG0RC_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
