(* CTL7D_2381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LG0LD_1LE0RE_1RF0LF_1RC1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RG0RD_1RE0LE_1LF0RF_1LC1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_01 : ~halts (TM_from_str "1RB0LE_0LC0LE_1RD0RC_0RE1RG_1LF1RF_0LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RE_1LD0LC_0LE1LG_1RF1LF_0RA0LE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_0LD1LC_0RE1LG_1RB0LC_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0RD1RC_0LE1RG_1LB0RC_0LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2381_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1LF_0LA1RG_0LF---_0RA1LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1RF_0RA1LG_0RF---_0LA1RC_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_0RD1RD_0LE0RG_1LB1LE_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0LD1LD_0RE0LG_1RB1RE_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LA0RG_0LD0LG_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LF_1RA0LG_0RD0RG_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD---_1LA0LE_1RF1LA_0LG0RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD---_1RA0RE_1LF1RA_0RG0LA_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RG_1LE1RF_1RA1LA_1RE0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD0LG_1RE1LF_1LA1RA_1LE0RC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD0LC_1RE1LD_1RF1LG_1LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD0RC_1LE1RD_1LF1RG_1RD1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RF_0LE---_1LF1LE_1RB0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LF_0RE---_1RF1RE_1LB0LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_10 : ~halts (TM_from_str "1RB0LE_1LC---_1LG1RD_0RF1LA_1RD0LD_1LC1RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG1LD_0LF1RA_1LD0RD_1RC1LD_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_11 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LD0LC_0LE0LF_1RE1LD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_0RD0RC_0RE0RF_1LE1RD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0LA_1RD1LG_1RE0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA0RA_1LD1RG_1LE0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LB_0RA1RE_1LF1RD_---1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RB_0LA1LE_1RF1LD_---1LG_0LC0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_14 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD1LC_1RA0LA_0LG0RF_1LC0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_0RD1RC_1LA0RA_0RG0LF_1RC0LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_15 : ~halts (TM_from_str "1RB0LE_1LC1LF_0LG1RD_0RB1LA_1RD0LD_0RC---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0RG1LD_0LB1RA_1LD0RD_0LC---_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_16 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD0RD_1LA1RC_---1LF_1RE0LA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD0LD_1RA1LC_---1RF_1LE0RA_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_17 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RD_1LG0RE_1RB1LF_0RC1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD1LD_1RG0LE_1LB1RF_0LC1RD_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LE0RB_1LA0LD_1LG---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RE0LB_1RA0RD_1RG---_0RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RF_1LE1LD_1LA0LE_0RE1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD1LF_1RE1RD_1RA0RE_0LE1LG_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_20 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0LG_0RE0RA_1LF0LA_1LA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0RG_0LE0LA_1RF0RA_1RA0RC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LB_0LA---_1LF1LE_1LA1RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RB_0RA---_1RF1RE_1RA1LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2381_22 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_23 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LE0LA_1RA0LA_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_0RE0RA_1LA0RA_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2381_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RF_1LA0LA_0RD0LA_0LF0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LF_1RA0RA_0LD0RA_0RF0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
