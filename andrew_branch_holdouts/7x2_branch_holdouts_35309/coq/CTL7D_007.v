(* CTL7D_007.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_00 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1RG_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1LG_1LA---_1LG1RE_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RC_1LE0RC_1LA0RF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RC_1LE0RC_1LA1LF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RF_---1LE_0LC1LB_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LF_---1RE_0RC1RB_0LG1LG_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_---1RD_1LE1RF_1RF0LF_1LA0RB_0LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_---1RD_1LE1RF_1RF0LF_1LA0RB_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_---1RD_1LE1RF_1RF0LF_1LA0RB_0LF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_09 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_10 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0RF1LC_1RD1LB_---1RA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_0LF1RC_1LD1RB_---1LA_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_11 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE0LG_---1LF_1RA0LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0RC_1RE0RG_---1RF_1LA0RC_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_12 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE1RB_---1LF_1RA0LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0RC_1RE1LB_---1RF_1LA0RC_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1RD1LC_0LB0RD_0LA1LF_0LE1LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_14 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0RE_0LE0RF_1LF---_1LG0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD0LE_0RE0LF_1RF---_1RG0RF_0LA0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_15 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0RE_0LE1RE_1LF---_1LG0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD0LE_0RE1LE_1RF---_1RG0RF_0LA0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_16 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0RE_0LE1RF_1LF---_1LG0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD0LE_0RE1LF_1RF---_1RG0RF_0LA0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1RF_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB0RD_1RC0RD_0LA1LF_0LE1LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC1RF_0RA1RG_0LC0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB0RD_1RC1LF_0LA1LG_0RC0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD0RC_0RB1LD_0LA1LF_0LE1LG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_20 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RE_0RA1RF_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD0RC_0RB1LE_0LA1LF_0LE1LG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_0LB0RC_0LA1LF_0LE1LG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_22 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RE_1RG0LC_0LF0LE_0LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD0LE_1LG0RC_0RF0RE_0RC---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_23 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RE_1RG0LC_0LF0RF_0LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD0LE_1LG0RC_0RF0LF_0RC---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_24 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RE_1RG0LC_0LF1LE_0LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD0LE_1LG0RC_0RF1RE_0RC---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
