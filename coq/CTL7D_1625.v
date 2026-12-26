(* CTL7D_1625.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1625) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_00 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RD_1LE1RG_1RA0LE_---1RE_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LD_1RE1LG_1LA0RE_---1LE_0RA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_01 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD1RB_1LE0RD_0LG0LF_1RC---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD1LB_1RE0LD_0RG0RF_1LC---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_02 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LB1RD_1RE1RC_1RF1LE_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1RB1LD_1LE1LC_1LF1RE_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_03 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LB0LE_1LG0RF_---0RA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RB0RE_1RG0LF_---0LA_0LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_04 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD0RA_1LE0RC_1LA0LD_---1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD0LA_1RE0LC_1RA0RD_---1LG_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_05 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD0RE_1RE1LC_1LF1LA_---1LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LA_1LD0LE_1LE1RC_1RF1RA_---1RG_0LC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1RE_1LF0RF_---0RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1LE_1RF0LF_---0LG_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1625_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_1LG0RD_0RB---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_1RG0LD_0LB---_0RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_08 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0RA_0LE1LA_0LA1LF_1LG---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0LA_0RE1RA_0RA1RF_1RG---_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_09 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1RB_1LA1LE_0RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD1LF_1RE1LB_1RA1RE_0LG1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1LF0LB_1LB1RC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1RF0RB_1RB1LC_1LF0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_11 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1RE0RB_0RB---_0LG0RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA0RD_1LE0LB_0LB---_0RG0LG_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_12 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LF0LD_1LE0LG_1LC0RC_1RB---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RF0RD_1RE0RG_1RC0LC_1LB---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1625_13 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB0LE_0RF1LB_0RG1RF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1RB0RE_0LF1RB_0LG1LF_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_14 : ~halts (TM_from_str "1RB0LA_1LC1RA_1LD1LB_0RE0LE_1RF1RD_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1RD1RB_0LE0RE_1LF1LD_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_15 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LA0LD_1RE0LC_0RB1RF_1RG---_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RA0RD_1LE0RC_0LB1LF_1LG---_0RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1625_16 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1RD_0RG0RE_1LE1LA_1RA0RD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_---1LD_0LG0LE_1RE1RA_1LA0LD_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1625_17 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1RE0RG_0RF1LA_1LD0LG_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_1LE0LG_0LF1RA_1RD0RG_0RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1625_18 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_0LE1LD_0RF1RG_1RC1RF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LE_0RE1RD_0LF1LG_1LC1LF_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_19 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RC_1LE0LF_0LF1LE_0LA1LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LC_1RE0RF_0RF1RE_0RA1RG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_20 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RG_1LF1LE_1RE0LB_1RC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LG_1RF1RE_1LE0RB_1LC0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_21 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LC1RD_0RF0LE_0RB1LB_1RG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1RC1LD_0LF0RE_0LB1RB_1LG1RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_22 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RF_1LA1LE_1LD0LD_0LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD1LF_1RA1RE_1RD0RD_0RG0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_23 : ~halts (TM_from_str "1RB0LA_1RC0RG_0LD1RE_1LF0LC_0RF---_0RG0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0RD1LE_1RF0RC_0LF---_0LG0RB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1625_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1RF_0LE1LF_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1LF_0RE1RF_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
