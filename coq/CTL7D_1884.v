(* CTL7D_1884.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1884) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LB0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RB0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1LA1LD_1RA0RF_1RE1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1RA1RD_1LA0LF_1LE1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1LD_1LE0LC_1RF0RF_1RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LA1RD_1RE0RC_1LF0LF_1LA0RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LB_1LE0LC_1RC---_0RA0RB_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RB_1RE0RC_1LC---_0LA0LB_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF1LD_1RE0LC_---1RB_1RA1RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LF1RD_1LE0RC_---1LB_1LA1LG_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_05 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_06 : ~halts (TM_from_str "1RB0RG_1RC0LA_0LD1RE_1LF0RE_1LC0RF_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_0RD1LE_1RF0LE_1RC0LF_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_07 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE1RG_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE1LG_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1884_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0LB_1LB0LE_1RA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LF_1RE0RB_1RB0RE_1LA0LF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_09 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0LE_0RF0LC_1RA0LC_1RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0RE_0LF0RC_1LA0RC_1LA1LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_10 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD---_1LE1RE_1LF0RA_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD---_1RE1LE_1RF0LA_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RA_---0LE_1LG0LF_1LE1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1LA_---0RE_1RG0RF_1RE1RE_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_12 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD0RB_1LE1RA_1LF0LF_1RC0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD0LB_1RE1LA_1RF0RF_1LC0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_13 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_14 : ~halts (TM_from_str "1RB0RG_1RC1LF_0LD1RB_1RE1LD_1RA0LE_1LA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0RD1LB_1LE1RD_1LA0RE_1RA1LF_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_15 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_---0LE_1LF0LE_1LB1LF_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_---0RE_1RF0RE_1RB1RF_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_16 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_17 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LC0RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_18 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RF_1RA0LE_1LD0LD_1LA---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0LF_1LA0RE_1RD0RD_1RA---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_19 : ~halts (TM_from_str "1RB1LA_0LC0LC_---1LD_1RE0RF_1RA1RD_0RC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RC_---1RD_1LE0LF_1LA1LD_0LC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_20 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD0RG_0RE1RG_---0RF_1LF0LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD0LG_0LE1LG_---0LF_1RF0RA_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_21 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_22 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RF_1LE0LE_0LA0LD_1RG---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LF_1RE0RE_0RA0RD_1LG---_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_23 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1LG_1LE0LE_0LF1LD_0RA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD1RG_1RE0RE_0RF1RD_0LA0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1884_24 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LF_1LA0RE_0LB1LC_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RF_1RA0LE_0RB1RC_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
