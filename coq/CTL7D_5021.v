(* CTL7D_5021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5021) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5021_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LE_1LD0LA_1LA---_1LC0RB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RE_1RD0RA_1RA---_1RC0LB_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LG_1RE---_1LA1RE_1LE1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RG_1LE---_1RA1LE_1RE1RF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RB_1RE---_1LA1RE_1LE1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LB_1LE---_1RA1LE_1RE1RF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LC1RD_---1LE_0LF0LF_1LA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RC1LD_---1RE_0RF0RF_1RA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0LA_0LE1RG_1LA1LE_0LE1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0RA_0RE1LG_1RA1RE_0RE1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5021_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LC_1RE1RE_0RF---_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RC_1LE1LE_0LF---_1LG0RD_1RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0RE1RG_1LF0RF_0LA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1RC_0LE1LG_1RF0LF_0RA0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_1LE0RA_---1LF_0LG0LC_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_1RE0LA_---1RF_0RG0RC_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0LD_---1RE_1LF1RE_1LG1LA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LD0RD_---1LE_1RF1LE_1RG1RA_0LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_09 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RE1RD_1LF1RC_1RD0RG_0LA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LE1LD_1RF1LC_1LD0LG_0RA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5021_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LA0LA_1RA0LA_0RD1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RE1RD_1RA0RA_1LA0RA_0LD1RG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_11 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LE0LD_1LA1LE_0RF1LC_---1LG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1RE0RD_1RA1RE_0LF1RC_---1RG_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LD_0LE1LF_0RA0LG_1RE1LB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RD_0RE1RF_0LA0RG_1LE1RB_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LD_1LA0RE_0LA1RC_---1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RD_1RA0LE_0RA1LC_---1RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5021_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LB_0RE1RF_0RA0LG_1RE---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RB_0LE1LF_0LA0RG_1LE---_0RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_15 : ~halts (TM_from_str "1RB0LF_1LC1LD_---0LD_1RD1RE_0LF0RA_1LA1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_---0RD_1LD1LE_0RF0LA_1RA1RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5021_16 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_17 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_0RA1LE_1LB1LE_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_0LA1RE_1RB1RE_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_18 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_1LA1LE_1LB1LE_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_1RA1RE_1RB1RE_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_19 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LF1LD_0RE0LC_---1LF_1RG0RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RF1RD_0LE0RC_---1RF_1LG0LB_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_20 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LB0LD_0LE0LC_1RE0RA_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RB0RD_0RE0RC_1LE0LA_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_21 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD1LC_0RE1LB_1RD0LF_0LE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RD1RC_0LE1RB_1LD0RF_0RE1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_22 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RA_0RE1RG_1LE0LA_1RC0LG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LA_0LE1LG_1RE0RA_1LC0RG_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_23 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD---_1RE0RA_1LF0RG_1RG1LA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD---_1LE0LA_1RF0LG_1LG1RA_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5021_24 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RE_1LE0RG_1LF1RC_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1LE_1RE0LG_1RF1LC_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
