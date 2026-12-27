(* CTL7D_5052.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5052) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_0LE1LD_1RF1LE_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_0RE1RD_1LF1RE_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_1LE1LD_0LF0LE_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_1RE1RD_0RF0RE_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_1LE1LD_1RF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_1RE1RD_1LF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1LE1LD_1RF0LE_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1RE1RD_1LF0RE_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_04 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RC_0LE0LB_1RF0LF_1LG1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0LD1LC_0RE0RB_1LF0RF_1RG1RG_0RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_05 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD---_1RE1LA_1LD1LF_1RG1RF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD---_1LE1RA_1RD1RF_1LG1LF_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_06 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD---_1RE1LA_1LD1RF_1RG1RF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD---_1LE1RA_1RD1LF_1LG1LF_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_07 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RA_1RE0RE_0LF1RF_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LA_1LE0LE_0RF1LF_1RA0LG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_08 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1RF_1LE1LE_0LA0LE_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD1LF_1RE1RE_0RA0RE_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_09 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1RF_1LE1LE_0LA0LE_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD1LF_1RE1RE_0RA0RE_1LG0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RE_1LA0LA_0LF0RG_0RA---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LE_1RA0RA_0RF0LG_0LA---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RA_1LE1LF_0LA0LF_1LA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LA_1RE1RF_0RA0RF_1RA---_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_12 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0LF_0RE1RG_1LB1RC_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1LD0RF_0LE1LG_1RB1LC_1RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_13 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1RF_1LE1LE_0LA0LE_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1LD1LF_1RE1RE_0RA0RE_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RD_1LE1RG_1RA0LF_1LA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LD_1RE1LG_1LA0RF_1RA1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_15 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RA_1RE0RE_0LF1RF_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LA_1LE0LE_0RF1LF_1RA0LG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_16 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE0RG_1LA1LF_1RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE0LG_1RA1RF_1LA1RE_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_17 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE1RG_1LA1LF_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE1LG_1RA1RF_1LA1RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_18 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE1RG_1LA1LF_1RA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE1LG_1RA1RF_1LA1RE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5052_19 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1RE1RE_0LF---_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1LE1LE_0RF---_1LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_20 : ~halts (TM_from_str "1RB0LD_0RC1RE_0RD---_1LA0LF_0RF0RC_1RD0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0LD---_1RA0RF_0LF0LC_1LD0RG_1LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_21 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1LG_1LA0LF_1RA1RG_1RF1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1RG_1RA0RF_1LA1LG_1LF1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_22 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_0RE0LB_1LF---_1LC0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_0LE0RB_1RF---_1RC0RC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5052_23 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5052_24 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_1RE0LF_0RA1RD_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_1LE0RF_0LA1LD_0RG0LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
