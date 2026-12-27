(* CTL7D_5589.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5589) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5589_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_0LC0LB_0RF0RG_1RB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_0RC0RB_0LF0LG_1LB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5589_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_0LC0LB_0RF0RG_1RB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_0RC0RB_0LF0LG_1LB0RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_02 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LG1LD_1LE---_1RA1LG_0RA0LE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RG1RD_1RE---_1LA1RG_0LA0RE_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LC1LD_0LE0LD_0RF1RC_0RG1LG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RC1RD_0RE0RD_0LF1LC_0LG1RG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RF0LF_1RB0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LG1RE_0LF0RF_1LB0RG_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1RA0LE_1LA0LG_1RB1LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB---_1LA0RE_1RA0RG_1LB1RE_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0LC_1LE1LD_0RA1LB_1LD1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0LD0RC_1RE1RD_0LA1RB_1RD1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_07 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1LA_0LC0LA_0RF---_0RG0LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1RA_0RC0RA_0LF---_0LG0RD_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_08 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LG_0LE1LF_1LF0LD_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RG_0RE1RF_1RF0RD_0LB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_09 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RE0LD_0RE1LB_0RF1RE_---1RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LE0RD_0LE1RB_0LF1LE_---1LA_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_11 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RG1LD_0RE1LB_1LF1RE_---1LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LG1RD_0LE1RB_1RF1LE_---1RC_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5589_13 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RF_1LE0LD_0LA0LD_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LF_1RE0RD_0RA0RD_1RG1LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
