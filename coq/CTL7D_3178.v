(* CTL7D_3178.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_00 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_---0RF_0RA1LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_---0LF_0LA1RC_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_01 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_1LA1RF_---1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_1RA1LF_---1LE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD1LD_0LE1LC_1RF0LD_0RE1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD1RD_0RE1RC_1LF0RD_0LE1LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1LB0RB_1RA1LF_1LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1RB0LB_1LA1RF_1RC0RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_04 : ~halts (TM_from_str "1RB1RG_1LC1RG_---0LD_1LE0LB_0LF1LE_0RA0LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_---0RD_1RE0RB_0RF1RE_0LA0RE_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_05 : ~halts (TM_from_str "1RB1RG_1RC---_0LC1RD_1LE1LG_0LF1LF_1RC0LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RC1LD_1RE1RG_0RF1RF_1LC0RE_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3178_06 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_0LE0RA_1RC1LE_0LA0LG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_0RE0LA_1LC1RE_0RA0RG_0LF1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1LG1LE_0LD1LF_0LB1LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1RG1RE_0RD1RF_0RB1RE_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RG_1LE0LF_1LF0LB_1RA0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LG_1RE0RF_1RF0RB_1LA0LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LD_1LE0RF_1RB0LB_1RA---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0RD_1RE0LF_1LB0RB_1LA---_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RG_1RE---_1LB1LF_1LE0RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LG_1LE---_1RB1RF_1RE0LA_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_1LA0LD_0RF0RC_0LC---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_1RA0RD_0LF0LC_0RC---_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_14 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD1RA_1RC0LE_1LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD1LA_1LC0RE_1RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3178_15 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
