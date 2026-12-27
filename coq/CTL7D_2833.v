(* CTL7D_2833.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2833) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_00 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD0LD_1RE1LG_1LA0LB_0RE1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LD0RD_1LE1RG_1RA0RB_0LE1RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE1LA_1LC1RD_1RD0LE_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0RE1RA_1RC1LD_1LD0RE_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_02 : ~halts (TM_from_str "1RB1LF_0LC1RG_---0LD_1RE0RF_1LA1LA_1LA0LE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_---0RD_1LE0LF_1RA1RA_1RA0RE_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RE_1LE0RF_0RC1LF_0LA0RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LE_1RE0LF_0LC1RF_0RA0LG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0RE0RG_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0LE0LG_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_0RE---_0LF0RG_1LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_0LE---_0RF0LG_1RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_06 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LB_1RG1RE_---0LB_1LG0RC_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RB_1LG1LE_---0RB_1RG0LC_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_07 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LD1LC_1LE1RF_1RA0RG_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RD1RC_1RE1LF_1LA0LG_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_08 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_0LG1LB_0LB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_0RG1RB_0RB0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1RD_1RA---_0LA1RF_0RG1RF_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LC1LD_1LA0RF_0RB1RD_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RC1RD_1RA0LF_0LB1LD_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RA_0RF1LE_1LA1RE_1RD0LG_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LA_0LF1RE_1RA1LE_1LD0RG_0RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_12 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC1RB_1LG0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC1LB_1RG0RA_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_13 : ~halts (TM_from_str "1RB1LF_1RC0LC_1RD0LA_1RE0RC_0LC1RG_1LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RC_1LD0RA_1LE0LC_0RC1LG_1RA1RC_---1LE") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD---_1RE1LD_0RG0LF_0LD1LA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD---_1LE1RD_0LG0RF_0RD1RA_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_15 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RG_0LE0LA_1LA0LD_1LE0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LG_0RE0RA_1RA0RD_1RE0LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LD_1LE1RA_1LA0LE_1LG0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RD_1RE1LA_1RA0RE_1RG0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2833_17 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1LG_0RE1RF_1LF0RA_0LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1LD1RG_0LE1LF_1RF0LA_0RA0RF_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_18 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0LA_1LE0RG_1LA0RA_0LA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0RA_1RE0LG_1RA0LA_0RA1RD_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LC_0RE0LA_1LC1RB_0RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RC_0LE0RA_1RC1LB_0LG1RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_21 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_1LE0LE_1LA1LB_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_1RE0RE_1RA1RB_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LF_0RE0LD_1RF1RG_1LD1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RF_0LE0RD_1LF1LG_1RD1RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_23 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_0RA1RA_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_0LA1LA_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2833_24 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD1RD_1RG0LE_1LF0RA_1LA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD1LD_1LG0RE_1RF0LA_1RA0RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
