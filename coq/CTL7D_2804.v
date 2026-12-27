(* CTL7D_2804.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2804) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_00 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LA0LD_1RE0LC_1RE1RF_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RA0RD_1LE0RC_1LE1LF_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2804_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_1LF0LF_1LC1LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_1RF0RF_1RC1RE_0LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_03 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LF0RD_---1LE_1LC0RA_1LG0LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RF0LD_---1RE_1RC0LA_1RG0RB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0LC0LF_1RA0LA_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0RC0RF_1LA0RA_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_1RE0LC_1RF1RD_1LD0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_1LE0RC_1LF1LD_1RD0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_1LE0LB_1LA0LG_1RA0LF_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_1RE0RB_1RA0RG_1LA0RF_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LC_1LA0LE_0RC1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RC_1RA0RE_0LC1LG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_09 : ~halts (TM_from_str "1RB1RG_1LC1LA_---1LD_0LE0LF_0RF0LB_1RB0LF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---1RD_0RE0RF_0LF0RB_1LB0RF_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_---1RE_0RF1RA_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_---1LE_0LF1LA_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LC0LF_1RA0RD_1RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_0RC0RF_1LA0LD_1LC1RD_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LE0LD_0RF1RA_1RA---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_0RE0RD_0LF1LA_1LA---_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_13 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_0RA1RF_---0RE_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_0LA1LF_---0LE_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LD_0LF1RB_1RD---_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RD_0RF1LB_1LD---_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_15 : ~halts (TM_from_str "1RB1RG_1LC1RC_---1LD_0LE0LD_1RF0LA_1RF1LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_---1RD_0RE0RD_1LF0RA_1LF1RA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1LA0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1RA0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_18 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE0RE_1RA1LC_1LE0LC_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE0LE_1LA1RC_1RE0RC_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_19 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD0RF_1LE1LB_0LA1LE_0RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0RD0LF_1RE1RB_0RA1RE_0LA0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2804_20 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_21 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2804_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0LG_1LG1LE_---0LF_1LC0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0RG_1RG1RE_---0RF_1RC0RF_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LC1RD_1LE1RF_0LB1LB_0LA---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0RC1LD_1RE1LF_0RB1RB_0RA---_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2804_24 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LE0RD_1LD1LF_1LA0LD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RE0LD_1RD1RF_1RA0RD_0LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
