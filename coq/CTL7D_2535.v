(* CTL7D_2535.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2535) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RE_1LE1LA_1RA1LC_---1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LE_1RE1RA_1LA1RC_---1LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1LA1LC_0LE1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1RA1RC_0RE1RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_03 : ~halts (TM_from_str "1RB0RF_0RC0RE_0LD0RA_1LE0LG_1RC1LD_0RC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_0RD0LA_1RE0RG_1LC1RD_0LC0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_04 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0RC_0LD1LE_1LF0LC_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0LC_0RD1RE_1RF0RC_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1LD_1LE1RA_0LF0RC_1LC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1RD_1RE1LA_0RF0LC_1RC0RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_1LC1LE_1RA0LD_1RG0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE0RD_1RC1RE_1LA0RD_1LG0LE_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LG_0RA0LG_1RD1RE_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RG_0LA0RG_1LD1LE_0LG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_1RE0LE_1RB1LD_1RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_1LE0RE_1LB1RD_1LC0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD1LC_1LA1LB_1RG1LF_0LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RD1RC_1RA1RB_1LG1RF_0RE0RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2535_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_0RE1RE_0LC1RA_---1RD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_0LE1LE_0RC1LA_---1LD_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_11 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1RE1LD_0RF1LC_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LG0RD_1LE1RD_0LF1RC_1LA0RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_0LE0LF_0RB1LB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_0RE0RF_0LB1RB_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_1RE1LD_0RF1LC_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LG0RD_1LE1RD_0LF1RC_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA1RE_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA1LE_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1RE0LB_1LG0LA_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_1LE0RB_1RG0RA_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1RC0LC_1RA1LE_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_1LC0RC_1LA1RE_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC1RG_1RA1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC1LG_1LA1LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_18 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1LF1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1RF1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_19 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1LA0LG_0LE0RC_1RA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0RD_1RA0RG_0RE0LC_1LA0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_20 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG1RD_1LF0RE_0LD1LC_1RA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RG1LD_1RF0LE_0RD1RC_1LA0RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LC_1RE0RG_0RC0RF_0LD1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RC_1LE0LG_0LC0LF_0RD1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF1LD_1RE1LC_---0RC_1RA0LB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF1RD_1LE1RC_---0LC_1LA0RB_0LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2535_23 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_1LE---_0LB1LD_1RA1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1RD_1RE---_0RB1RD_1LA1LG_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2535_24 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LC_0LE0LB_1RF0LG_1RA0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0RC_0RE0RB_1LF0RG_1LA0LF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
