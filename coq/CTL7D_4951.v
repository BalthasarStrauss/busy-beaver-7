(* CTL7D_4951.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4951) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0RA_1LE1RA_1LF1LG_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0LA_1RE1LA_1RF1RG_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB1RF_0LF1RB_1RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB1LF_0RF1LB_1LC1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LE1LF_1RB0RA_1LD1LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1RE1RF_1LB0LA_1RD1RG_0RE1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4951_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0RC_1RB1RF_0RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0LC_1LB1LF_0LB0RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LC_1RE0RA_0RB1RB_1LG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RC_1LE0LA_0LB1LB_1RG1LD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_1RA0RB_---0LF_1LG0LC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RE_1LA0LB_---0RF_1RG0RC_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LE_1LG0LE_1RF1LE_0RC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB0RE_1RG0RE_1LF1RE_0LC1RD_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0RF_1RG0LF_---0RA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0LF_1LG0RF_---0LA_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4951_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0RG_1LE0LB_1LA0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0LG_1RE0RB_1RA0RE_0LG---_1LD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_09 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0RD_1LE1LC_0LF0LE_1RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD0LD_1RE1RC_0RF0RE_1LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_10 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1LC_1LE1LC_0LF0LE_1RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1RC_1RE1RC_0RF0RE_1LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_11 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RG0RD_1LE0RA_1LF1RE_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1LG0LD_1RE0LA_1RF1LE_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_12 : ~halts (TM_from_str "1RB0LC_1LC---_1RA0LD_1LE0LA_0LF1LC_1RG0RF_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LA0RD_1RE0RA_0RF1RC_1LG0LF_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_13 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1LD_1RE0LG_1RF0RE_1RA0RD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LA1RD_1LE0RG_1LF0LE_1LA0LD_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RE1LD_1LA0LF_0RD1RB_0LA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LE1RD_1RA0RF_0LD1LB_0RA0RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_15 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RF1RE_1RB---_1RG0RA_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LF1LE_1LB---_1LG0LA_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_1LE1RF_1RF1LG_1LE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_1RE1LF_1LF1RG_1RE0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LB0RB_1LA0LG_1RD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RB0LB_1RA0RG_1LD0LA_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_18 : ~halts (TM_from_str "1RB0LC_1LC1LC_---1LD_1LE0LB_0LF1LE_1RF0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RC_---1RD_1RE0RB_0RF1RE_1LF0LG_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_19 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RE1LA_0RC0RA_1RF---_0RG1RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LE1RA_0LC0LA_1LF---_0LG1LD_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_20 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LG1RD_1LF1RE_1LA0RF_1RE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RG1LD_1RF1LE_1RA0LF_1LE0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LF_0RF1LD_0RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RF_0LF1RD_0LB0RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LA1RD_---1LE_0RG1LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RA1LD_---1RE_0LG1RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1LB_1RG0LF_1RE0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE1RB_1LG0RF_1LE0RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4951_24 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LE1LA_0RB1RB_---1LF_0LG0RB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RE1RA_0LB1LB_---1RF_0RG0LB_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
