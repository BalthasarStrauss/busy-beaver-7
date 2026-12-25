(* CTL7D_564.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 564) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_00 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RB0RD_1LE1LG_0LF---_0LG0RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LB0LD_1RE1RG_0RF---_0RG0LD_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_01 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RG1RD_0RE0LF_1LD1LB_0RA1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LG1LD_0LE0RF_1RD1RB_0LA1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_02 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RF0LD_1LE0LB_0RB1LC_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_1LF0RD_1RE0RB_0LB1RC_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_03 : ~halts (TM_from_str "1RB0RC_1LA1RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_04 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD0LC_0RB0LG_0RF---_1RA0LA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD0RC_0LB0RG_0LF---_1LA0RA_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_05 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1LC_1LA0LC_---1RF_0LG0RG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1RC_1RA0RC_---1LF_0RG0LG_0RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_564_06 : ~halts (TM_from_str "1RB0RC_1LA1RG_1LD0LC_1LE0LA_0RF1LA_---1RA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LG_1RD0RC_1RE0RA_0LF1RA_---1LA_1RF0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_07 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_08 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE0LG_1LF0LA_1RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE0RG_1RF0RA_1LD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_09 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_564_10 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA0RG_0RA1LF_1RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA0LG_0LA1RF_1LB1RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_564_11 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA0RG_0RF1LF_1RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA0LG_0LF1RF_1LB1RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_564_12 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_1RA1RG_0RA1LF_0RF1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_1LA1LG_0LA1RF_0LF1RA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_13 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD0LF_1LE1LD_1RA1LC_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD0RF_1RE1RD_1LA1RC_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_14 : ~halts (TM_from_str "1RB0RC_1LB0RC_1LD1RC_1LE1RB_0LA1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_1RD1LC_1RE1LB_0RA1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_15 : ~halts (TM_from_str "1RB0RC_1LB0RC_1LF1RD_1RE1RB_0LA---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_1RF1LD_1LE1LB_0RA---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_16 : ~halts (TM_from_str "1RB0RC_1LB0RC_1RF0LD_1LE1RG_1RA0LE_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_1LF0RD_1RE1LG_1LA0RE_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_17 : ~halts (TM_from_str "1RB0RC_1LB1LA_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RA_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_18 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LE_1LA0LG_1RF0RC_0RA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RE_1RA0RG_1LF0LC_0LA1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_19 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD0LE_0RA1LA_1LF---_0LC0LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD0RE_0LA1RA_1RF---_0RC0RG_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_20 : ~halts (TM_from_str "1RB0RC_1LB1RA_0RD0LF_1RE0RG_1LA0RF_1LG---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_0LD0RF_1LE0LG_1RA0LF_1RG---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_21 : ~halts (TM_from_str "1RB0RC_1LB1RA_1RD0LD_1RE1LG_1LF0LA_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_1LD0RD_1LE1RG_1RF0RA_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_22 : ~halts (TM_from_str "1RB0RC_1LB1RC_0RB0LD_1LE1LA_0LA0LF_---1LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_0LB0RD_1RE1RA_0RA0RF_---1RG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_23 : ~halts (TM_from_str "1RB0RC_1LC---_---0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_---0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_564_24 : ~halts (TM_from_str "1RB0RC_1LC---_0LF1RD_1RE1LD_0RB1RA_0RG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0RF1LD_1LE1RD_0LB1LA_0LG0RG_1LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
