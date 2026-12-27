(* CTL7D_2756.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2756) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_00 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LD0LB_1RE0RA_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RD0RB_1LE0LA_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_01 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1LD_0LB1LA_1RF0LE_0LD0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LE1RD_0RB1RA_1LF0RE_0RD0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2756_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1RD0RA_1RE0LD_1LB1RG_0LB1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1LD0LA_1LE0RD_1RB1LG_0RB1RC_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2756_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE0LF_0LD1LF_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RF_1RE0RF_0RD1RF_1RA1RG_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_04 : ~halts (TM_from_str "1RB1LC_0RC0RC_1LD0LG_0LE0LD_1RE1LF_0LA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LC_1RD0RG_0RE0RD_1LE1RF_0RA1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_05 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_---1RE_1LA1RF_0LG1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_---1LE_1RA1LF_0RG1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_06 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_---1RE_1LA1RF_1LA1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_---1LE_1RA1LF_1RA1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2756_07 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD1RC_1LA0LE_1LF0LC_1LG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD1LC_1RA0RE_1RF0RC_1RG0LB_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_08 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_1RA0LA_1RF0RE_1RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_1LA0RA_1LF0LE_1LB1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_09 : ~halts (TM_from_str "1RB1LC_1LA0LE_0RD0LA_1RF1LB_---1LD_1RB1RG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_0LD0RA_1LF1RB_---1RD_1LB1LG_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LA_---1RE_1LA1RF_0RA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RA_---1LE_1RA1LF_0LA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RD_1RA0LF_0RG1RD_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1LD_1LA0RF_0LG1LD_1RA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LG_---1LB_0RA1RF_0RD1RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RG_---1RB_0LA1LF_0LD1LB_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2756_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_0LE0LG_0RF1RB_1LE1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_0RE0RG_0LF1LB_1RE1LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RG1RB_0LF1RD_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LG1LB_0RF1LD_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_15 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD0LA_0RE0LE_1RA---_1RG0RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD0RA_0LE0RE_1LA---_1LG0LA_0LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_16 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0RE1LB_1RA0LE_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_0LE1RB_1LA0RE_1LG1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_17 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA0RA_0LF0LA_0RA---_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA0LA_0RF0RA_0LA---_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LF_1RE1LD_0RB1RE_0LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RF_1LE1RD_0LB1LE_0RA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_1RF1RB_---1RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1LB0LE_1LF1LB_---1LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_0RF0RE_---1LA_1RG0RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_0LF0LE_---1RA_1LG0LC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_21 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LD_0RE0RD_0LB0LF_1LF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RD_0LE0LD_0RB0RF_1RF1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_22 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1RG0RE_1RF1LE_---1RB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD0RA_1LG0LE_1LF1RE_---1LB_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_23 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1RA0RB_1RD0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RA_1LA0LB_1LD0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2756_24 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0RE0LF_---0LF_1RG1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0LE0RF_---0RF_1LG1LG_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
