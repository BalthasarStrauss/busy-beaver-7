(* CTL7D_5012.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5012) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_1RE0RC_1RF0LD_1RB1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_1LE0LC_1LF0RD_1LB1LF_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_01 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD1LD_1LE1LC_0LF0LE_1RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1RD1RD_1RE1RC_0RF0RE_1LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_02 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0LG_1RE1LD_1LF0RD_---0LA_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0RG_1LE1RD_1RF0LD_---0RA_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_03 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_0LG0RE_1RF1LC_1RD0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_0RG0LE_1LF1RC_1LD0LF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_04 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LF1LD_1LE1LA_0RF1LG_1RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RF1RD_1RE1RA_0LF1RG_1LA1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_1LE1LA_0LC0LG_1RA---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_1RE1RA_0RC0RG_1LA---_0RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RB0RE_1RF---_0RG0LC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LB0LE_1LF---_0LG0RC_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RB0RE_1RF---_0RG1LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LB0LE_1LF---_0LG1RF_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5012_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LB1LF_0LF0RA_1RD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RB1RF_0RF0LA_1LD0RG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LD0LD_1LE1LD_1RF1LA_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RD0RD_1RE1RD_1LF1RA_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1LD_0LC---_1LF0RF_1LA0RA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1RD_0RC---_1RF0LF_1RA0LA_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_11 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LD1LA_1RE1LB_0RF---_0RG0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_0RD1RA_1LE1RB_0LF---_0LG0RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_12 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE0RA_1RA1RD_0LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE0LA_1LA1LD_0RB1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RG1LD_1RE0LF_---1RD_1LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LG1RD_1LE0RF_---1LD_1RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1RE---_1RF1LF_0RA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RC_1LE---_1LF1RF_0LA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG0LE_---1RB_0RB1LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG0RE_---1LB_0LB1RD_1RB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_16 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG1LE_---1LA_0RB1LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG1RE_---1RA_0LB1RD_1RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_17 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_0RG1LE_---1LA_0RB1LD_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_0LG1RE_---1RA_0LB1RD_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG1LA_0RE0LE_---1RF_1LC1RF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG1RA_0LE0RE_---1LF_1RC1LF_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5012_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_1LC1LG_1RF0RB_0LA0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_1RC1RG_1LF0LB_0RA0LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LD_1RE1LC_0RF1LA_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RD_1LE1RC_0LF1RA_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5012_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_0RG1LE_1RG0LB_0RA0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1LD_0LG1RE_1LG0RB_0LA0LE_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0LD_1LE1LD_1RF1LA_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0RD_1RE1RD_1LF1RA_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LC_0RA0LC_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_0RC1RC_0LA0RC_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5012_24 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
