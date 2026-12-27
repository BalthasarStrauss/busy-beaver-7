(* CTL7D_4816.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4816) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_00 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_1RF0RA_1RG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_1LF0LA_1LG---_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_01 : ~halts (TM_from_str "1RB0RD_1LC1LA_---1LD_1RE0LG_1RA1RF_0LA1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_---1RD_1LE0RG_1LA1LF_0RA1RG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_02 : ~halts (TM_from_str "1RB0RD_1LC1LB_0LE0LD_0LB1RG_0RF1RA_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_0RE0RD_0RB1LG_0LF1LA_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_03 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LB_0LC1LE_1RG1RA_1LB1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD0RB_0RC1RE_1LG1LA_1RB1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LB_0LC1LE_1RG1RA_1RB1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD0RB_0RC1RE_1LG1LA_1LB1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RG1RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1LA0LC_1LF0RG_0RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1RA0RC_1RF0LG_0LA1LF_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RB_0RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LB_0LB1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RE1LC_1LF0RA_---0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1LE1RC_1RF0LA_---0RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_09 : ~halts (TM_from_str "1RB0RD_1RC0LA_0LD0RB_1LG1RE_1RF0LA_1RD---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_0RD0LB_1RG1LE_1LF0RA_1LD---_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0RB_1LC1RA_1RF1LE_0LD0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0LB_1RC1LA_1LF1RE_0RD0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_11 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0RB_1LD0LE_1LA0LF_1RD0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0LB_1RD0RE_1RA0RF_1LD0RG_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_12 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0RB_1LD0LE_1LA1LF_0LE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0LB_1RD0RE_1RA1RF_0RE1RG_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_13 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LE_1RA0LC_1RF1LC_0RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RE_1LA0RC_1LF1RC_0LB0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4816_14 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0RF_1LB0LE_0LB---_0RA0RG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0LF_1RB0RE_0RB---_0LA0LG_1LC1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_15 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0LE_0RF0LC_1LC1RG_1LA1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0RE_0LF0RC_1RC1LG_1RA1LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_0RG0LD_0RG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_0LG0RD_0LG---_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_17 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_0RG0LD_0RG---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_0LG0RD_0LG---_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_18 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RE_1RA0LC_1LF---_0RA1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LE_1LA0RC_1RF---_0LA1RG_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_19 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RB_1LD0LE_1LA0LF_0RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0LB_1RD0RE_1RA0RF_0LG0RE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_20 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE1RC_1RF0LC_0RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE1LC_1LF0RC_0LG0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_21 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE1RC_1RF0LC_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE1LC_1LF0RC_1LG0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4816_22 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0LC_1RE0LA_1RF---_0RG1RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0RC_1LE0RA_1LF---_0LG1LE_1RC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_23 : ~halts (TM_from_str "1RB0RE_0LC0LG_---0LD_1RE1LF_1RA1RD_1LB0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_---0RD_1LE1RF_1LA1LD_1RB0RG_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4816_24 : ~halts (TM_from_str "1RB0RE_0LC0LG_---0LD_1RE1LF_1RA1RD_1LF0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_---0RD_1LE1RF_1LA1LD_1RF0RG_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
