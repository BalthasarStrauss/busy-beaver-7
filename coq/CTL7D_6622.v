(* CTL7D_6622.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6622) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_00 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0RF1LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0LF1RF_1RE1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_01 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0RC_0LC1LF_1LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0LC_0RC1RF_1RE0RG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_02 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RA_0LE1LF_1LB1LD_1LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LA_0RE1RF_1RB1RD_1RD0RG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_03 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD1LC_0RE0LD_1LF0RG_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD1RC_0LE0RD_1RF0LG_1RA0RF_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_04 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF1RD_1LE0LE_0LB0LD_0RA---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LG_1LF1LD_1RE0RE_0RB0RD_0LA---_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_05 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1LD_1RB0LC_0RG1RF_1LE1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1RD_1LB0RC_0LG1LF_1RE1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_06 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1LC_0LE1LD_1LF1LC_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1RC_0RE1RD_1RF1RC_1LG1LF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_07 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LG1LD_0LE1RA_0LF1LC_1LB---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RG1RD_0RE1LA_0RF1RC_1RB---_1RA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_08 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_09 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1LA_1LG0LE_1LC0LF_1LA1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1RA_1RG0RE_1RC0RF_1RA1LC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RA0LA_1RG0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_0RD---_0RE1RD_1LA0RA_1LG0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_11 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LF_1LF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RF_1RF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_12 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LD_1LD0LF_1RG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RD_1RD0RF_1LG0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LE_1LC1LF_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RE_1RC1RF_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_14 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE0RA_0LB1RD_1LB1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE0LA_0RB1LD_1RB1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_15 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE0RE_0LB0RD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE0LE_0RB0LD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_16 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RF0LD_1LE1LG_0LF---_0RB1LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LG_0LF0RD_1RE1RG_0RF---_0LB1RF_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_17 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_1RF0LE_1LD1RG_---1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_1LF0RE_1RD1LG_---1RG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_18 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RE_0LE0LC_0RB0LG_0LA---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LE_0RE0RC_0LB0RG_0RA---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_0RE0LC_1RF0LG_0LC1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_0LE0RC_1LF0RG_0RC1LG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_20 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_0RE1LC_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_0LE1RC_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_21 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0LG_1RB0RF_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA0RB_1LE0RG_1LB0LF_0LB0LF_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6622_22 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_0LC0RE_1RB1LC_1LG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA1RB_0RC0LE_1LB1RC_1RG1LD_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_23 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RA0LB_0LE0LC_0RF---_1LE0RC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LA0RB_0RE0RC_0LF---_1RE0LC_1LB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6622_24 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1RG_1LE0LA_0LF---_0RB0LB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1LG_1RE0RA_0RF---_0LB0RB_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
