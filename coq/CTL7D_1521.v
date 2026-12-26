(* CTL7D_1521.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1521) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_00 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RF0LD_1LE0RG_1LC0LE_---1RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_0LF0RD_1RE0LG_1RC0RE_---1LA_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_01 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_1RD0LF_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_1LD0RF_1RG1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_02 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LD_0RD0LC_1RA1RF_0RG---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RD_0LD0RC_1LA1LF_0LG---_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA0LD_1LE1LF_1LC0RB_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA0RD_1RE1RF_1RC0LB_1RG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RD0LD_0RE0LG_0LF0RD_1LB---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LD0RD_0LE0RG_0RF0LD_1RB---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_---1RD_1LG1RE_0LF0RD_1LA1LE_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_---1LD_1RG1LE_0RF0LD_1RA1RE_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_06 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0RD_0RF0LE_1LD0LE_---1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0LD_0LF0RE_1RD0RE_---1LA_0RC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA1LD_0LB---_0LC1RF_0RG1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA1RD_0RB---_0RC1LF_0LG1RF_0LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LE1RD_0LG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RE1LD_0RG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_09 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1RE0LF_0LB0RE_1RC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_1LE0RF_0RB0LE_1LC1RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE0LD_0RB0LC_1LA1LB_0RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RE0RD_0LB0RC_1RA1RB_0LA1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA1LD_1RA0LE_1RF0LB_1LC---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA1RD_1LA0RE_1LF0RB_1RC---_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_12 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_13 : ~halts (TM_from_str "1RB0RC_1LC1LB_0LD0LB_1RE0RA_1RF---_1RD1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_0RD0RB_1LE0LA_1LF---_1LD1LG_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1LF_0RF0LE_1RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1RF_0LF0RE_1LA1LF_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_15 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_0LE0LD_1RE1LF_1LD1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_0RE0RD_1LE1RF_1RD1LA_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_16 : ~halts (TM_from_str "1RB0RC_1RC0LA_0RD0LG_0RE0RA_1LE0LF_0LB1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0LD0RG_0LE0LA_1RE0RF_0RB1LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_17 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD1RA_1LF0LE_0LA1LE_1LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_0RD1LA_1RF0RE_0RA1RE_1RG1RB_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_18 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD1RG_0LE0LD_1RF1LC_1LA---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD1LG_0RE0RD_1LF1RC_1RA---_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_19 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LB1RE_0LA1LE_0RG0LF_1LC1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_1RB1LE_0RA1RE_0LG0RF_1RC1RD_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_20 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LC0LD_1RE0LE_1RA1LE_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RC0RD_1LE0RE_1LA1RE_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_21 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RD0RB_1LE0RF_0LG0LF_1LA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1LD0LB_1RE0LF_0RG0RF_1RA0RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_22 : ~halts (TM_from_str "1RB0RD_0LC0RG_1LD1LC_1RE0LB_1RA0RF_0RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LG_1RD1RC_1LE0RB_1LA0LF_0LD1LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1521_23 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RG1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LG1LC_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1521_24 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RB1LD_0LE0LA_1LC1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_1LB1RD_0RE0RA_1RC1RE_1LG1LB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
