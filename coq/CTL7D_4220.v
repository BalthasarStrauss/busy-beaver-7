(* CTL7D_4220.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4220) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RA_0LF1LA_0RG0RC_0LC0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LA_0RF1RA_0LG0LC_0RC0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1RA_---0LE_1RF0LF_0RB1LD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1LA_---0RE_1LF0RF_0LB1RD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RD_1RG0LE_0LF0LA_1RA1LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LD_1LG0RE_0RF0RA_1LA1RC_0LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_03 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LG1LE_1LA0RF_1RE1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RG1RE_1RA0LF_1LE1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_04 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LD0RB_0LA1LE_0RG0RF_1LD1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RD0LB_0RA1RE_0LG0LF_1RD1LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD0RG_---0LE_1RA0LF_1LE0LG_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD0LG_---0RE_1LA0RF_1RE0RG_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1LE1LA_---1LF_0LG0LD_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1LD1LB_1RE1RA_---1RF_0RG0RD_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4220_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RB_1RG0LE_1RF0LA_0RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LB_1LG0RE_1LF0RA_0LA---_1LF1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RA_1RC1LE_1LC0LA_0RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD1LA_1LC1RE_1RC0RA_0LG1RC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD1LF_1LE0LA_1RA0LD_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD1RF_1RE0RA_1LA0RD_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1LE1RG_1LF0LE_1LA1LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1RE1LG_1RF0RE_1RA1RD_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LA_1RF0RE_1RG0LC_0RA1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RA_1LF0LE_1LG0RC_0LA1LD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_12 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RE_0LA0LB_0LA1RF_0RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LE_0RA0RB_0RA1LF_0LG1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RG_1RC1LA_---0LF_0LG0LB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LG_1LC1RA_---0RF_0RG0RB_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_14 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LG_1LB1LA_---0LF_0LB0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RG_1RB1RA_---0RF_0RB0LA_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_15 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_1LE1RF_0RG0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_1RE1LF_0LG0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD---_1RE0LF_1LA0RA_0LB0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1LD---_1LE0RF_1RA0LA_0RB0RG_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4220_17 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RB_0LE0LD_0RA1LA_1RG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LB_0RE0RD_0LA1RA_1LG0LD_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_18 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD---_1RE0LG_0LB1LB_1LA0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD---_1LE0RG_0RB1RB_1RA0LA_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_19 : ~halts (TM_from_str "1RB1LE_0LC---_0RG1RD_1LA1RF_1LF0LA_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LG1LD_1RA1LF_1RF0RA_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_20 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1LD_0LE0LD_1RE1RF_1LC0RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RG1RD_0RE0RD_1LE1LF_1RC0LF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_21 : ~halts (TM_from_str "1RB1LE_0LC0LB_1LD1LB_1RA1LC_---0RF_0LA1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1RD1RB_1LA1RC_---0LF_0RA1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_22 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RA0LD_1RC1LC_1LG1LF_0LC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LA0RD_1LC1RC_1RG1RF_0RC0RA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_23 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LD1LC_1RE0RA_1RF---_1LG1RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_0RD1RC_1LE0LA_1LF---_1RG1LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4220_24 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LA_1RB1RA_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_---1RA_1LB1LA_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
