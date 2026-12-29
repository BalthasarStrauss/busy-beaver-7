(* CTL7D_6742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6742_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_1RB0LD_1LA0RC_---1RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_1LB0RD_1RA0LC_---1LG_1LD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6742_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_1RB0LD_1LA0RC_---1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_1LB0RD_1RA0LC_---1LG_1LD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_02 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0RG_0LA1LE_1LF1LF_1LD0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0LG_0RA1RE_1RF1RF_1RD0RE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_03 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RE_1LB0LB_1LE0RA_0RG0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0LD1LE_1RB0RB_1RE0LA_0LG0RG_1RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6742_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RF_1LE1LD_1RC0LD_1RG0RF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LF_1RE1RD_1LC0RD_1LG0LF_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_05 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0LD_0LE0RE_1LA0LG_1RB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD0RD_0RE0LE_1RA0RG_1LB1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0LA_1LE1RE_0LB1RF_0RC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD0RA_1RE1LE_0RB1LF_0LC0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_07 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1LE_1LC0RA_1LG1LF_1LC0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD1RE_1RC0LA_1RG1RF_1RC0RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_08 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1LF_---0LE_1RF0LB_0RG1LC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1RF_---0RE_1LF0RB_0LG1RC_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_09 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0LE_1LE1LF_1RD1LF_1RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0RE_1RE1RF_1LD1RF_1LA1LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6742_10 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA1LE_0LD1LF_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA1RE_0RD1RF_0LG1LC_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_11 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LC0LD_1RA0RE_1LD1LG_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RC0RD_1LA0LE_1RD1RG_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_12 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LC0LD_1RA0RE_1LD0RC_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RC0RD_1LA0LE_1RD0LC_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_13 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LF_---0LE_1RF0LB_0RG1LC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1RF_---0RE_1LF0RB_0LG1RC_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_14 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD1RA_1LA0LB_1LE1LC_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_0LD1LA_1RA0RB_1RE1RC_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6742_15 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0RB_0LE0LC_1RA0LG_1LC---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0LB_0RE0RC_1LA0RG_1RC---_0RC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_16 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA0LC_1LD0RA_0LG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RE_1LA0RC_1RD0LA_0RG---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_17 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RA_0RA0LE_1LF0LD_0LD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LA_0LA0RE_1RF0RD_0RD0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6742_18 : ~halts (TM_from_str "1RB0RG_0LC---_1RA0RD_1RE0LF_1RF0RG_1LD1LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LA0LD_1LE0RF_1LF0LG_1RD1RF_1LC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_19 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_1LE0LF_1RF---_1LB0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_1RE0RF_1LF---_1RB0RF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_20 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_1RE1LB_1LF1RD_---0LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LA0LD_1LE1RB_1RF1LD_---0RG_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_21 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1LE0LD_1LA1LD_0RG1RA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_---1RD_1RE0RD_1RA1RD_0LG1LA_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_22 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_1LG1RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_1RG1LF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_23 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_1RG1RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_1LG1LF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6742_24 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_1LG1RF_---1RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_1RG1LF_---1LE_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
