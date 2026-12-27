(* CTL7D_2639.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2639) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2639_00 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LA1LD_1LB0RB_1RE1RD_0LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RA1RD_1RB0LB_1LE1LD_0RA0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2639_01 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RB0LD_1LC0LF_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LB0RD_1RC0RF_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC0RA_0RC1RF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC0LA_0LC1LF_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1RC---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RD_0LB1RA_1LC---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_1RE0LA_0RA---_0RC0RG_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_1LE0RA_0LA---_0LC0LG_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LB_1RE1LA_1RA0LB_---1RD_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RB_1LE1RA_1LA0RB_---1LD_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1RD_1RB1RE_1LF0RC_1RA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1LD_1LB1LE_1RF0LC_1LA0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_07 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_1RD0RE_1LF1RE_1RG1LB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1RD_1LD0LE_1RF1LE_1LG1RB_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_0LC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_0RC1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1LF1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1RF1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2639_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_1LB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_1RB0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RF_0RE0RG_1RF---_1LA0LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LF_0LE0LG_1LF---_1RA0RD_1LC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RF_0RA0RE_1LB---_1LG1RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LF_0LA0LE_1RB---_1RG1LD_0RA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_13 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RG_1LE0LE_---1RA_1LB1LF_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LG_1RE0RE_---1LA_1RB1RF_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RC_1RA0RE_---1LC_1RD0LG_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LC_1LA0LE_---1RC_1LD0RG_1LG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_15 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1RG_1RE0RE_1LF1RB_1LA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1LG_1LE0LE_1RF1LB_1RA1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LE_1RE0LB_1LF0RA_1RE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RE_1LE0RB_1RF0LA_1LE0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_17 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LC1RD_0RE0RG_1LF0RF_1LB0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0RC1LD_0LE0LG_1RF0LF_1RB0RB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_18 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_0LG0RE_1LF0LG_1LA0LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_0RG0LE_1RF0RG_1RA0RA_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_19 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_1RF1RE_0LC1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_1LF1LE_0RC1LE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_20 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_---1RE_0RF0RA_1LG1RD_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_---1LE_0LF0LA_1RG1LD_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_21 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF1RD_1LE1LB_1RC1LA_1RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LF1LD_1RE1RB_1LC1RA_1LA---_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1LD_0LE1LD_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1RD_0RE1RD_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_23 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE1RA_1LF0LA_0LA1RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RE1LA_1RF0RA_0RA1LE_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2639_24 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LA1RA_0LE1LD_1RF0LE_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RA1LA_0RE1RD_1LF0RE_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
