(* CTL7D_971.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 971) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LC_1RE0RF_1LF1LD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD0RC_1LE0LF_1RF1RD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_01 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE0LD_1RA0LC_0RF1LA_1RG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LE0RD_1LA0RC_0LF1RA_1LG---_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LE1RD_1LG1RC_1LF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RE1LD_1RG1LC_1RF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_03 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RB0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_971_04 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RF_1LC1LE_0LB1LG_1RC0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LF_1RC1RE_0RB1RG_1LC0LA_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_05 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LG_1RE1LC_0RA0RF_1LC0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RG_1LE1RC_0LA0LF_1RC0LC_0RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_06 : ~halts (TM_from_str "1RB0RD_0RC0LC_1LA1RC_1RA0LE_1LD0LF_1LB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_1RA1LC_1LA0RE_1RD0RF_1RB1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_07 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0LD_1RE1RA_1LF0LC_1RC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0RD_1LE1LA_1RF0RC_1LC1RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_08 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD1RA_1RB0LE_0LG1LF_0RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD1LA_1LB0RE_0RG1RF_0LA0RC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_09 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1LE1RA_1RG0LF_1RE0LE_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RA---_1RE1LA_1LG0RF_1LE0RE_1RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_10 : ~halts (TM_from_str "1RB0RD_0RC1RF_0LD1LA_1RE0LC_1LC1RD_0RG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_0RD1RA_1LE0RC_1RC1LD_0LG0RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_971_11 : ~halts (TM_from_str "1RB0RD_0RC1RG_0LD---_1LE1RA_1RD1LF_1RA1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_0RD---_1RE1LA_1LD1RF_1LA1RG_1RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_12 : ~halts (TM_from_str "1RB0RD_1LC---_0RE0RD_1RC0LD_1LF1RA_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LE0LD_1LC0RD_1RF1LA_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD1LC_0RE1RF_0RA1RE_---1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD1RC_0LE1LF_0LA1LE_---1RG_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_14 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RD1LA_1LE1RD_0LA1LF_---1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LD1RA_1RE1LD_0RA1RF_---1RG_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_15 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RE0LD_1RA0LG_0RF0LG_1RG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LE0RD_1LA0RG_0LF0RG_1LG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_16 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0RG_1LD1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0LG_1RD1LC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_17 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1LD_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1RD_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_971_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_1LE1RA_1RA0RG_0RB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RD0RC_1RE1LA_1LA0LG_0LB1LE_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_19 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0RA_0LC0LB_0RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0LA_0RC0RB_0LC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_20 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA0LD_0RE0LG_0LC0RE_1RA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA0RD_0LE0RG_0RC0LE_1LA---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_21 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LD0LC_1RE1RG_1RC0RF_1LD1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RD0RC_1LE1LG_1LC0LF_1RD1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_22 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LA0LB_1LB1RE_---0RF_1RG1RA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1RA0RB_1RB1LE_---0LF_1LG1LA_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_23 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LF0RB_1RE0LB_---0LF_1RG1RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1RF0LB_1LE0RB_---0RF_1LG1LF_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_971_24 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RF_1RB1LB_0RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LF_1LB1RB_0LG1LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
