(* CTL7D_3510.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3510) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LC0RE_1LF0LF_1RA1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LE_0RC0LE_1RF0RF_1LA1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_1LD0RA_0LG---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_1RD0LA_0RG---_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_02 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD1LC_0RE0LB_1LF---_0LG0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD1RC_0LE0RB_1RF---_0RG0LF_1LA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RF0RD_---1RE_1LB0LB_1LE0RA_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LF0LD_---1LE_1RB0RB_1RE0LA_1RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_0RF1RG_1RD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_0LF1LG_1LD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1LE1LC_1RF0LC_---1RE_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA1RD_1RE1RC_1LF0RC_---1LE_0RC0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_06 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_---1LE_0RF0LE_1RG0RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_---1RE_0LF0RE_1LG0LC_0LA1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_07 : ~halts (TM_from_str "1RB0RG_1LC1LC_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0LC0RG_1RF0RC_0RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0RC0LG_1LF0LC_0LA1LB_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_09 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD0LC_1RE1RB_0RD1RF_1LA---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0RD0RC_1LE1LB_0LD1LF_1RA---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RB_---0LE_0LF0LB_1RG1LA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LB_---0RE_0RF0RB_1LG1RA_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1LE0LE_1RF0LD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LF_1RE0RE_1LF0RD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_12 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RB_1LG0LE_---0LF_0LC0RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD1LB_1RG0RE_---0RF_0RC0LF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RA_1LE0LD_0LF0LG_1RA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LA_1RE0RD_0RF0RG_1LA---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_0LF1LE_1RA0LD_0LE1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LE_0RF1RE_1LA0RD_0RE1RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_15 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RA_---0RE_1RA0LF_1LG0LE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LA_---0LE_1LA0RF_1RG0RE_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_16 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD0RA_1LE1LG_1LB---_0RE0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0LD0LA_1RE1RG_1RB---_0LE0RG_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_17 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE1LF_0LF0RF_1RG1LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---1RD_1LE1RF_0RF0LF_1LG1RB_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_18 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LG1LD_1RE0LB_0RF1RE_1LB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RG1RD_1LE0RB_0LF1LE_1RB1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_19 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_20 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RF_1LE0LE_0LA0LD_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LF_1RE0RE_0RA0RD_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3510_21 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0LA_1LE1RC_1LF0LA_0LA---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD0RA_1RE1LC_1RF0RA_0RA---_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_22 : ~halts (TM_from_str "1RB1LA_0RC1LF_0LD1RG_1RE1LB_1LA1RB_---0LA_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0RD1LG_1LE1RB_1RA1LB_---0RA_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RD_0LE0RA_---1LF_1RD0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LD_0RE0LA_---1RF_1LD0RG_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3510_24 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0RG_0LE1RA_1LF1RB_0LF0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0LG_0RE1LA_1RF1LB_0RF0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
