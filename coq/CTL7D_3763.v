(* CTL7D_3763.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3763) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_00 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0RA_1LE0RA_0LF1LD_0LG0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RF0LA_1RE0LA_0RF1RD_0RG0LB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_01 : ~halts (TM_from_str "1RB1RD_1LC---_1LE0RA_1LE0RA_0LF1LC_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE0LA_1RE0LA_0RF1RC_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LE1LD_0LC0LB_1RA1LG_1LB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RE1RD_0RC0RB_1LA1RG_1RB0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0LE0RG_0LG0RC_0LD1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0RE0LG_0RG0LC_0RD1RB_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LD0LB_0RE0LF_---1RF_0RG0RC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RD0RB_0LE0RF_---1LF_0LG0LC_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_05 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_06 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LD0RE_0RF1RA_---1LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RD0LE_0LF1LA_---1RG_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_07 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_0LB0RE_---1RF_1RG1RF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_0RB0LE_---1LF_1LG1LF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE0RG_1RC1RE_0LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE0LG_1LC1LE_0RC1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LF1LD_1LA1LE_---0LC_1RG1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RF1RD_1RA1RE_---0RC_1LG1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_1LA1LE_---0LC_1RG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_1RA1RE_---0RC_1LG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_11 : ~halts (TM_from_str "1RB1RD_1LC1RC_1LE1RA_1RC---_1RG0LF_1RE0LE_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1RE1LA_1LC---_1LG0RF_1LE0RE_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_12 : ~halts (TM_from_str "1RB1RD_1LC1RC_1RE0LD_0LE0LF_0RF0RA_1LC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1LE0RD_0RE0RF_0LF0LA_1RC1LG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LF1LD_1LE0RA_1LB1LC_1LG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RF1RD_1RE0LA_1RB1RC_1RG0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_14 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RG1LC_0LA0LC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LG1RC_0RA0RC_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_15 : ~halts (TM_from_str "1RB1RD_1RC0LE_1RD---_0LB1RG_0LF1LE_0LA0RA_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1LD---_0RB1LG_0RF1RE_0RA0LA_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3763_16 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD1LD_1LE0LD_1RB0LA_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1LD1RD_1RE0RD_1LB0RA_0LG0RA_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_17 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1LE1RA_1RG0LF_1RE0LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_1RD---_1RE1LA_1LG0RF_1LE0RE_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_18 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1RE1LF_1RA1LG_---0RB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1LE1RF_1LA1RG_---0LB_0RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_19 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LD_0RE0LF_1LA0RB_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD0RD_0LE0RF_1RA0LB_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_20 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD1LB_1LE1LC_0RF0RC_---0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1RD1RB_1RE1RC_0LF0LC_---0LA_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_21 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_22 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LA1RE_1LB0LA_0RF0RD_1LD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RA1LE_1RB0RA_0LF0LD_1RD1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_23 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3763_24 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD1LE_1LB0RA_0LF---_1LG0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD1RE_1RB0LA_0RF---_1RG0RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
