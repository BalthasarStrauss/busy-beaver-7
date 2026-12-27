(* CTL7D_5169.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5169) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_00 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LE1LD_0RE0RE_1RA0LC_1RG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RE1RD_0LE0LE_1LA0RC_1LG---_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LE1LA_1RC0LB_0RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA0RD_1RE1RA_1LC0RB_0LE0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_02 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RB_1LE0LD_1RB0LC_1RG---_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0LB_1RE0RD_1LB0RC_1LG---_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1LA_1LF0RE_0LA1LC_0RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD1RA_1RF0LE_0RA1RC_0LG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1RG_1LE1LD_1RB1LF_1RD0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1LG_1RE1RD_1LB1RF_1LD0RD_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_0LA1LD_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_0RA1RD_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_07 : ~halts (TM_from_str "1RB0RG_0LB0LC_1LD0RC_1LE0LF_1RF0LA_1LD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0RC_1RD0LC_1RE0RF_1LF0RA_1RD1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5169_08 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LF0LD_1LE---_0LC1RA_1RB1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RF0RD_1RE---_0RC1LA_1LB1RD_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5169_09 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD0LD_1LE1LD_0RF1LC_---1LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1LD0RD_1RE1RD_0LF1RC_---1RG_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_10 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LB---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RB---_0RE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LB0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_1RE0LE_0LB0LF_---1LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_1LE0RE_0RB0RF_---1RA_1LE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5169_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE1LD_1LB0LF_0LC1RF_0LB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE1RD_1RB0RF_0RC1LF_0RB1LA_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_0LE0LF_0RA1RB_0LC---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_0RE0RF_0LA1LB_0RC---_1RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_15 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD0LD_1RE0LC_0RF0RD_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD0RD_1LE0RC_0LF0LD_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_16 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1RF0LE_0RB1LE_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1LF0RE_0LB1RE_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_17 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1LE_0LA0LC_1LF0RG_0LB---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1RE_0RA0RC_1RF0LG_0RB---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_18 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0LA0LF_0LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0RA0RF_0RD0LA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_19 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RF_1LE1LD_0RF1LG_---1LA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD1LF_1RE1RD_0LF1RG_---1RA_1LD0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_20 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_0LA0LE_0LA0RF_0LC---_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_0RA0RE_0RA0LF_0RC---_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB---_0RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_1RD1LD_1RB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_1LD1RD_1LB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5169_23 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RG_---1LE_0LG0LF_0LE1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LG_---1RE_0RG0RF_0RE1RF_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5169_24 : ~halts (TM_from_str "1RB0RG_1RC1LA_1RD0RD_1LE0LD_1RF1LD_1RA0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RA_1LD0LD_1RE0RD_1LF1RD_1LA0LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
