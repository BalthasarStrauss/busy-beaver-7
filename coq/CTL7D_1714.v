(* CTL7D_1714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LD_---1LD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RD_---1RD_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1LG_1LA0LD_1RF0LE_1RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1RG_1RA0RD_1LF0RE_1LG---_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_02 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_1LE1RB_1LA0LB_---0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD0LE_1RE1LB_1RA0RB_---0RG_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_03 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD0LF_1RE1LD_1LA0RD_---1LG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1RD0RF_1LE1RD_1RA0LD_---1RG_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_04 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_0LE1LC_1LA1LF_1LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_0RE1RC_1RA1RF_1RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1714_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD0LA_1RD1LE_0LF1LC_0LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0RD0RA_1LD1RE_0RF1RC_0RG1RC_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_06 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LB_1RE1RF_1LF0RG_1LA1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RB_1LE1LF_1RF0LG_1RA1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_07 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0RD_0LB1RG_1RF0RC_1LB0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LE0LD_0RB1LG_1LF0LC_1RB0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_08 : ~halts (TM_from_str "1RB1LB_0LC0LF_---0LD_1RE1LA_1RF0RG_1LF1LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_---0RD_1LE1RA_1LF0LG_1RF1RD_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_0RA0RC_0RF1RE_---1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_0LA0LC_0LF1LE_---1LG_0LD1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_10 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD1LC_1RE0LD_1RA1RG_1RC1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1LD1RC_1LE0RD_1LA1LG_1LC1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_11 : ~halts (TM_from_str "1RB1LB_0LC1LA_1LD1LB_1RE0LF_1RA0RF_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1RD1RB_1LE0RF_1LA0LF_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1714_12 : ~halts (TM_from_str "1RB1LB_0LC1LG_---1LD_1RE0RF_1LC1RF_1LA1RE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_---1RD_1LE0LF_1RC1LF_1RA1LE_0RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_13 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0LG_1RE1LG_1LF0RG_1LC0LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_0LD0RG_1LE1RG_1RF0LG_1RC0RF_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_14 : ~halts (TM_from_str "1RB1LB_0RC1RG_0RD0LF_1LD1LE_0LF---_1LA1LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_0LD0RF_1RD1RE_0RF---_1RA1RD_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_15 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LE_1LA0RE_1LC0LF_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RE_1RA0LE_1RC0RF_1LA1RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_16 : ~halts (TM_from_str "1RB1LB_1LA1LC_---0LD_1RE0LG_1RF0RD_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_---0RD_1LE0RG_1LF0LD_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_17 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RG0LE_0RG1RF_1RE---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LG0RE_0LG1LF_1LE---_1LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_18 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE0LF_0RF1RF_0LA1RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1LE0RF_0LF1LF_0RA1LE_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_19 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RG0LD_1RE1LD_0RF1LC_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_0LG0RD_1LE1RD_0LF1RC_1LA0RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_20 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA1LD_0LC1LG_0RD0RF_1LB0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA1RD_0RC1RG_0LD0LF_1RB0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_21 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RB0RE_1RD1RF_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LB0LE_1LD1LF_0LG1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_22 : ~halts (TM_from_str "1RB1LB_1LC1LG_0RE1LD_1RE---_1LF0RC_1LA0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_0LE1RD_1LE---_1RF0LC_1RA0RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_23 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1714_24 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD1LG_1LE0RC_0LA---_0LB1LD_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD1RG_1RE0LC_0RA---_0RB1RD_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
