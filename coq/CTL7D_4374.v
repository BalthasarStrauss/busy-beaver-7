(* CTL7D_4374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_00 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RE_1LA1LD_---1RF_1RA0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD0LE_1RA1RD_---1LF_1LA0RA_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_0LA1LC_0LF0RB_1RC0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_0RA1RC_0RF0LB_1LC0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_1LE0LD_0RF0LF_1LA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_1RE0RD_0LF0RF_1RA0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_03 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RG_1LA0LD_0RF1LB_1LD---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LG_1RA0RD_0LF1RB_1RD---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_04 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RA_---1LE_1RA1LF_0LB0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LA_---1RE_1LA1RF_0RB0RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_05 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RE_1LA0LC_0RB1RC_1LC1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LE_1RA0RC_0LB1LC_1RC1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG1LE_---1LF_0LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG1RE_---1RF_0RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LD_1LE1RA_0LF1LF_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RD_1RE1LA_0RF1RF_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LA1LD_---0RF_1LF0RD_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LB_1RA1RD_---0LF_1RF0LD_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_09 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RF1LD_0LE0LC_0RC1LG_0RA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LF1RD_0RE0RC_0LC1RG_0LA1RE_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_10 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1RD_0LB---_0LF0LC_0RC1LD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RE_1LG1LD_0RB---_0RF0RC_0LC1RD_0LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_11 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RG1LD_1LE1LC_0RF---_1LF0LB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1LG1RD_1RE1RC_0LF---_1RF0RB_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_12 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LC_1RE0LA_0LA1RF_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RC_1LE0RA_0RA1LF_1LE0LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_---1LD_0RE1LA_1RA0LF_1LE0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_---1RD_0LE1RA_1LA0RF_1RE0RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4374_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LC0RC_0LG0LF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RC0LC_0RG0RF_1RE0RF_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1LF1RD_0LA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1RF1LD_0RA0LG_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_16 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_17 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC0RA_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_18 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_0LG0LE_1LB0LF_1LC1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1LE_0RG0RE_1RB0RF_1RC1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_19 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_20 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RB1RD_1LF0RC_0LA---_0RC0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0LB1LD_1RF0LC_0RA---_0LC0RG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_21 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LD1LC_0LE1LB_1RA0LC_1RF0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1RD1RC_0RE1RB_1LA0RC_1LF0LG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4374_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0RE1LG_1LA0LF_0LD0LE_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0LE1RG_1RA0RF_0RD0RE_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF1LG_1RF1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF1RG_1LF1RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4374_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_0LE1LD_1LA1LG_1RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_0RE1RD_1RA1RG_1LA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
