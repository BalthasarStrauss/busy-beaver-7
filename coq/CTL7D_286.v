(* CTL7D_286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD1LB_0RA1RD_0RD1LF_---0LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD1RB_0LA1LD_0LD1RF_---0RG_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RE1LD_1RA0LC_1RF1RG_0RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LE1RD_1LA0RC_1LF1LG_0LD0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RE1RD_1RF0LB_1LA0RF_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LE1LD_1LF0RB_1RA0LF_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RA1LB_1LE1LC_1LA1LG_---0RC_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LA1RB_1RE1RC_1RA1RG_---0LC_0LF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RB1RA_1LA1LE_1LA0RD_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LB1LA_1RA1RE_1RA0LD_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA0RD_1LE1RC_0LC1LD_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RA0LD_1RE1LC_0RC1RD_0LG1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RA_0LE1LD_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LA_0RE1RD_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB1LD_1RE0LC_1LA0LE_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB1RD_1LE0RC_1RA0RE_1LG---_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE0RF_1LC1LA_1LG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LD0LA_1RE0LF_1RC1RA_1RG1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD1LD_1RE0LC_1LA0LE_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LD1RD_1LE0RC_1RA0RE_1LG---_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_10 : ~halts (TM_from_str "1RB0LD_1LC1RG_---1LD_1RE1LD_0RB0RF_0LF1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_---1RD_1LE1RD_0LB0LF_0RF1RA_1RF0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_11 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LD1LC_1RE0LE_0RA1LF_---0LB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0RD1RC_1LE0RE_0LA1RF_---0RB_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_12 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LE1RD_0RF0RC_0LA0RE_1LE0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0RE1LD_0LF0LC_0RA0LE_1RE0LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_13 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF1RD_1RF0LE_---1LB_1LA0LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF1LD_1LF0RE_---1RB_1RA0RF_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_286_14 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF0RD_1RG1LE_0LF---_0RG0LA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RF0LD_1LG1RE_0RF---_0LG0RA_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_15 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RA0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LA0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_16 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD0RA_1LE0RF_1LC1LA_1LD1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD0LA_1RE0LF_1RC1RA_1RD1LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_17 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RE_1LC1LE_1RF0RA_1RG0RC_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RA0LE_1RC1RE_1LF0LA_1LG0LC_0LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_18 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RE_1RE1LD_0RC0LF_0LG1LC_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RA0LE_1LE1RD_0LC0RF_0RG1RC_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_19 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LE_1RE1LB_1LC0LF_0LA0RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RE_1LE1RB_1RC0RF_0RA0LG_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_20 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RA_1RE1RD_0LF0RF_1RG1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1LA_1LE1LD_0RF0LF_1LG1RG_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_21 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RE_1LE1LF_0LA0RG_1LG1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1LE_1RE1RF_0RA0LG_1RG1RD_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_22 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0LC_0RG0RE_1LF0LF_1RD0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0RC_0LG0LE_1RF0RF_1LD0RE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_286_23 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0LA1LD_0RF1RE_1LE1RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0RA1RD_0LF1LE_1RE1LG_0LB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_286_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0LA1LD_0RF1RE_1RG0LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0RA1RD_0LF1LE_1LG0RE_0LB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
