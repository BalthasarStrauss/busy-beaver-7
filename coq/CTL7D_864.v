(* CTL7D_864.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 864) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RD1RC_1LE0LD_1LF1LD_0RG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LD1LC_1RE0RD_1RF1RD_0LG0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD0LD_1RE0LA_1RB0RF_1LB0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD0RD_1LE0RA_1LB0LF_1RB0LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD0LD_1RE0LA_1RB0RF_1LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD0RD_1LE0RA_1LB0LF_1RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_03 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD0LD_1RE0LA_1RB1LF_1LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD0RD_1LE0RA_1LB1RF_1RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_864_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_0LE0LF_1RF1RF_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_0RE0RF_1LF1LF_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD0RF_1LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD0LF_1RD0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD0RF_1LD1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD0LF_1RD1LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_0RG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_0LG0LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_1LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_1RA1LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_1LF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_1RF1LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_1LG1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_1RG1LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_1RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_1LA1LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA0LA_1LD1RF_1RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA0RA_1RD1LF_1LA1LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RD1RF_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LD1LF_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_14 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0LB_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0RB_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_15 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0LC_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0RC_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_16 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0LE_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0RE_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_17 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0LF_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0RF_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_18 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0LG_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0RG_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_19 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0RB_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0LB_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_20 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0RD_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0LD_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_21 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF0RE_1RA---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF0LE_1LA---_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_22 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF1LC_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF1RC_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_23 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF1LF_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF1RF_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_864_24 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF1RA_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF1LA_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
