(* CTL7D_2668.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2668) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_00 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RC0RD_1LC1RE_1RF1RG_1LA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LC0LD_1RC1LE_1LF1LG_1RA1RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_01 : ~halts (TM_from_str "1RB0LB_1LC0LF_---1LD_1RE0LF_1RA0RD_1LD1LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_---1RD_1LE0RF_1LA0LD_1RD1RG_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2668_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RG1RA_1RE---_0RF0LE_0RC0RC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LG1LA_1LE---_0LF0RE_0LC0LC_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1RE1LB_1RA0RC_---1LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF0RD_1LE1RB_1LA0LC_---1RG_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1RD_---0RB_0LG0LF_1LA1RA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1LD_---0LB_0RG0RF_1RA1LA_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_05 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD0LC_1RD0RE_1LB1RE_0LG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RD0RC_1LD0LE_1RB1LE_0RG1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0LD_1RE1LG_0RB1LC_---0RD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0RD_1LE1RG_0LB1RC_---0LD_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_07 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_1RE---_1RG1RF_1RA0LC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB0LD_1LE---_1LG1LF_1LA0RC_1LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_08 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1LE_0LA1LD_---0RF_0LG0RD_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD1RE_0RA1RD_---0LF_0RG0LD_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_09 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD---_1LE0RG_1LF0LE_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD---_1RE0LG_1RF0RE_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2668_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD1RE_1LA1LD_0RF0RG_1RD0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD1LE_1RA1RD_0LF0LG_1LD0RD_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_11 : ~halts (TM_from_str "1RB0LC_0LA0RE_1RD1LA_1LC0RF_1RC0LA_1RD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1LD1RA_1RC0LF_1LC0RA_1LD1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_12 : ~halts (TM_from_str "1RB0LC_0LC---_1LD1LC_1RE0LA_1RG0RF_1RC0RD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD1RC_1LE0RA_1LG0LF_1LC0LD_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1RE1LA_1LC0RF_1RF0RA_1RE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1LE1RA_1RC0LF_1LF0LA_1LE0RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LD---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RD---_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_15 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RF_0LE0LD_1RE1LC_1LA0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1LF_0RE0RD_1LE1RC_1RA0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_16 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD0LA_1LB1RF_1LF1LG_1LC0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1LD0RA_1RB1LF_1RF1RG_1RC0LF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_17 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD1RF_1LE0LB_1RA0LE_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0RD1LF_1RE0RB_1LA0RE_0LA0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_18 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_0RE1LF_1LC0RF_0LC1LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_0LE1RF_1RC0LF_0RC1RF_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_19 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0LF1LE_1RF1LE_1LB0RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0RF1RE_1LF1RE_1RB0LG_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_20 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1RD_0RB0RD_1LE1LF_1LG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD1LD_0LB0LD_1RE1RF_1RG---_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_21 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LF_1RE0RG_0RA1RA_0LC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RF_1LE0LG_0LA1LA_0RC1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2668_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LA1RE_1RF0RG_1RB0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RA1LE_1LF0LG_1LB0LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0RA_1LF0RA_1LC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0LA_1RF0LA_1RC0LE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2668_24 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LG_0RE0LE_1LF---_1LA0RF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0RG_0LE0RE_1RF---_1RA0LF_1LB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
