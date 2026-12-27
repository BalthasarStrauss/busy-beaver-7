(* CTL7D_2847.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2847) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_00 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_0RB1RE_1RF---_0LF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_0LB1LE_1LF---_0RF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_01 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD1LC_1LE0RC_---0LF_1LB1RA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD1RC_1RE0LC_---0RF_1RB1LA_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2847_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0LD_1RE0LA_0LF1RF_0RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0RD_1LE0RA_0RF1LF_0LD1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2847_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RE0RA_1RF0RA_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RC_1LE0LA_1LF0LA_1LG0LD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0RC_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0LC_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LA_0RF1RE_0LB---_1RG0LB_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RA_0LF1LE_0RB---_1LG0RB_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE1LA_1RC1RA_1RF0RG_0LA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LE1RA_1LC1LA_1LF0LG_0RA0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RG1LD_1LA1LG_1RA0LF_0RA---_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LG1RD_1RA1RG_1LA0RF_0LA---_0LG0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LE1RF_1RD0RC_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RE1LF_1LD0LC_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---1RF_0RG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD1RC_1RA1LD_---1LF_0LG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2847_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD0LB_1RG1LE_1LC1RF_---0RD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD0RB_1LG1RE_1RC1LF_---0LD_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_11 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LE1RD_0LG1LA_1RF1LE_1LB0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1RE1LD_0RG1RA_1LF1RE_1RB0LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_12 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RD1LB_1RB0RE_1RA0LF_1RC1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_0LD1RB_1LB0LE_1LA0RF_1LC1RG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA0RB_1RE0LD_0RB0RF_1RG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA0LB_1LE0RD_0LB0LF_1LG---_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1RE0LA_1LA0RF_1LA1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1LE0RA_1RA0LF_1RA1LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LB1LD_1LE1RA_1LA0RC_1RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RB1RD_1RE1LA_1RA0LC_1LA0LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_16 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_0LE1RA_1LA1LE_0RB1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LG1RD_0RE1LA_1RA1RE_0LB1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_17 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LA1LC_0LG0RF_0RB1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RA1RC_0RG0LF_0LB1LE_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_18 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LG_1LE0RF_1LC0LE_1LC1RF_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD1RG_1RE0LF_1RC0RE_1RC1LF_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_19 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LD1RG_1LE0LE_1RF0LD_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RC_1RD1LG_1RE0RE_1LF0RD_1LA0LE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_20 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LF_1RE1LD_1LF0RD_---1LA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0RF_1LE1RD_1RF0LD_---1RA_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_21 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LE_0RB0LE_0LF1LF_0LC0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RE_0LB0RE_0RF1RF_0RC0LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_22 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD0LD_1LE1LA_0LF0RA_0LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD0RD_1RE1RA_0RF0LA_0RG---_1LG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_23 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RE_0LF1LE_1LG0RA_0RE0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LE_0RF1RE_1RG0LA_0LE0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2847_24 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD0RF_1LA1LD_0RG0LC_0LD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD0LF_1RA1RD_0LG0RC_0RD---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
