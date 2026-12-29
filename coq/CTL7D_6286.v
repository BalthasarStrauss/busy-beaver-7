(* CTL7D_6286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE0RA_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE0LA_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1RD_0LE1LD_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1LD_0RE1RD_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RC_1LF0LE_1RE1RB_1LG1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LC_1RF0RE_1LE1LB_1RG1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_03 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RB_0LE0LC_0RA0LF_1LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LB_0RE0RC_0LA0RF_1RG0LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD1RG_1LE0LF_0LB1LF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1LD1LG_1RE0RF_0RB1RF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_05 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_1LB1LE_0LC1LG_1RC1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_1RB1RE_0RC1RG_1LC1LE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RB_1LE0RC_1RC0LF_0LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RA0LB_1RE0LC_1LC0RF_0RA1RG_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD0RC_1LA1RC_1LB1LF_---0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD0LC_1RA1LC_1RB1RF_---0RG_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RF1LD_0RA0LG_0RB1LE_---1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LF1RD_0LA0RG_0LB1RE_---1LA_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1RC_1LE0RF_1LB0LG_1LD0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1LC_1RE0LF_1RB0RG_1RD0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_10 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1RC_1LE1LF_0LA0LG_1LA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1LC_1RE1RF_0RA0RG_1RA0RA_---0LB") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_11 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_0LD1RA_1LF1RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_0RD1LA_1RF1LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6286_12 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_1LF0LE_0LF0LD_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_1RF0RE_0RF0RD_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LC1LG_0LA0LF_1LG---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RC1RG_0RA0RF_1RG---_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_14 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LD0LE_1RF1LE_1LA0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RD0RE_1LF1RE_1RA0LG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0RD_1LC0LE_1LF1RE_1LA0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0LD_1RC0RE_1RF1LE_1RA0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_0LF0RE_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RE_0RF0LE_0LA---_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6286_17 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LE0RD_0RB1RD_0LA0LF_0RD0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RE0LD_0LB1LD_0RA0RF_0LD0RE_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LB0LD_0LE1LD_1RF---_0RF0RB_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RB0RD_0RE1RD_1LF---_0LF0LB_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_19 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD---_1LD1LE_0RA1RF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD---_1RD1RE_0LA1LF_0LB0LF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_20 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LG_1LE0LE_1LB1LF_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RG_1RE0RE_1RB1RF_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LF_0RA0RG_---1LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RF_0LA0LG_---1RG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_0RE0LF_1RA0RB_1LG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_0LE0RF_1LA0LB_1RG0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6286_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1LE_1LF---_0LC0LE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1RE_1RF---_0RC0RE_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6286_24 : ~halts (TM_from_str "1RB0RB_0RC0RB_0RD1LG_1LE1RE_0LE1RF_1RC---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_0LD1RG_1RE1LE_0RE1LF_1LC---_1RB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
