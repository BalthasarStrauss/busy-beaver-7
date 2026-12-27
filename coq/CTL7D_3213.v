(* CTL7D_3213.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3213) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_1RF1RG_0RB0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LC1LE_1LF1LG_0LB0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_01 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD1RG_1LE0RB_1LB0LF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1LD1LG_1RE0LB_1RB0RF_1RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0RC_1LE0RA_1LF1LF_1LC0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0LC_1RE0LA_1RF1RF_1RC0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1RE0LA_1RG1LF_0LE1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1LE0RA_1LG1RF_0RE1RA_1LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1RE1LG_0RB0LA_0LA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF0RD_1LE1RG_0LB0RA_0RA---_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LG0LD_1LE0LF_1RB0RA_1RE0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RG0RD_1RE0RF_1LB0LA_1LE0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_06 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LD0RC_1RE0LB_1RF---_1RG1LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_0RD0LC_1LE0RB_1LF---_1LG1RD_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_07 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LE1LD_1LE0RC_0LF0LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RE1RD_1RE0LC_0RF0RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_08 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LE0RD_1LF1RC_---1LD_1LA1LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1RE0LD_1RF1LC_---1RD_1RA1RG_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_09 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LA_1RE1RE_0RF0RG_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RA_1LE1LE_0LF0LG_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_10 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD1RF_1LE0RB_0LD1LB_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD1LF_1RE0LB_0RD1RB_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_11 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB1RF_1LA1RE_0RB---_0RG1RD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB1LF_1RA1LE_0LB---_0LG1LD_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_12 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD0RA_1LG0LE_0RA1LF_0LA---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD0LA_1RG0RE_0LA1RF_0RA---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_13 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RE_1LA1RE_0RC1LF_---0LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LE_1RA1LE_0LC1RF_---0RG_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_14 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LA1LD_---0LE_1RF0LF_0RG1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0RA1RD_---0RE_1LF0RF_0LG1RD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_15 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB1RE_0LG0LA_---0RF_1LC1RF_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB1LE_0RG0RA_---0LF_1RC1LF_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3213_16 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RA_---1LA_1RC0LF_1RB0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_0RD0LA_---1RA_1LC0RF_1LB0RG_1RE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_17 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0LF_0LA0RE_---1LC_1RB1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD0RF_0RA0LE_---1RC_1LB1LA_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_18 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_19 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_20 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LD0RF_1LE1LD_0RF1LG_1RB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RD0LF_1RE1RD_0LF1RG_1LB1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_21 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_22 : ~halts (TM_from_str "1RB0LC_0LA1RG_1LD0RB_1LE0RC_0RF0LC_1RD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LG_1RD0LB_1RE0LC_0LF0RC_1LD1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_23 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LA_0LE1RE_0RC1RF_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RA_0RE1LE_0LC1LF_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3213_24 : ~halts (TM_from_str "1RB0LC_0LC1LB_1LE0LD_1LB1LC_1RF---_0RA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RB_1RE0RD_1RB1RC_1LF---_0LA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
