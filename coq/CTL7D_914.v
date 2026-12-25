(* CTL7D_914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_00 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD1RA_---1LE_0LF0RC_1LG0LB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD1LA_---1RE_0RF0LC_1RG0RB_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_01 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LF_0RB0LG_1RC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RF_0LB0RG_1LC0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_0RB1LE_---0LF_1RD0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_0LB1RE_---0RF_1LD0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_04 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LC_1RE0LD_1RE0RF_1RA1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RC_1LE0RD_1LE0LF_1LA1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_05 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RG_1LE1RF_0LF1LE_0RB0LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LG_1RE1LF_0RF1RE_0LB0RF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_06 : ~halts (TM_from_str "1RB0RB_1RC0LB_1LD0RG_1RF0LE_1RD1LA_1RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1RD0LG_1LF0RE_1LD1RA_1LB0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_07 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RA_1LC1LE_1LF---_0LG1RB_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LA_1RC1RE_1RF---_0RG1LB_1RC1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_08 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0LE_1LE1RF_1RA1LC_1RB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD0RE_1RE1LF_1LA1RC_1LB0LE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_09 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LB---_0LE0LD_0RF0LB_1RG1RD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0RB---_0RE0RD_0LF0RB_1LG1LD_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RA_1LB0LE_1LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LA_1RB0RE_1RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_12 : ~halts (TM_from_str "1RB0RC_0LA0RE_1LD0RA_0LE---_1LF0LD_1LG0RF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LE_1RD0LA_0RE---_1RF0RD_1RG0LF_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_13 : ~halts (TM_from_str "1RB0RC_0LA1RF_1LD---_1LE0LE_1RF0LD_0RC1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LF_1RD---_1RE0RE_1LF0RD_0LC1LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_914_14 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RG_1RE0LC_0RF0RD_1RA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LG_1LE0RC_0LF0LD_1LA0LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_15 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_1RE1RG_1LA1RF_1RD0RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_1LE1LG_1RA1LF_1LD0LA_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_16 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1RC_1RA1LE_0LF1LG_0LB0LF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1LC_1LA1RE_0RF1RG_0RB0RF_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_17 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_0LE1LD_0RB0LF_1RG1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_0RE1RD_0LB0RF_1LG1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_914_18 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RA0LD_1LC0LE_1LF1LB_---0LC_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LA0RD_1RC0RE_1RF1RB_---0RC_1RE1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_19 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RE0LD_1LC0LC_1LG1RF_1RA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LE0RD_1RC0RC_1RG1LF_1LA0LE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_914_20 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LA1LD_0LC1LG_1RF0LF_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RA1RD_0RC1RG_1LF0RF_---0LA_1LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_21 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RD1RD_1LE0LE_1LA1LD_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LD1LD_1RE0RE_1RA1RD_1LG0LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_22 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LE0LD_1RE1RE_0RF0LC_1LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1RE0RD_1LE1LE_0LF0RC_1RC1LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_914_23 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1RE0LE_1LF1LE_1RA0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1LE0RE_1RF1RE_1LA0RG_0RE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_914_24 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LD_1RE1LG_1LF0LA_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RD_1LE1RG_1RF0RA_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
