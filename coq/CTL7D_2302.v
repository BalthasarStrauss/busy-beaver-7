(* CTL7D_2302.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2302) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_00 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD---_1RE0RF_1LA1LA_1LA0LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD---_1LE0LF_1RA1RA_1RA0RE_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_01 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD1LE_1RE0LA_0RF1LC_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1RC_0RD1RE_1LE0RA_0LF1RC_1RG0LE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_02 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RE0RD_0RB1RB_1LF0RG_0LA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LE0LD_0LB1LB_1RF0LG_0RA1RE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1RE1LD_1LA0RD_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1LE1RD_1RA0LD_1RB0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RB0LF_0LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_1LB0RF_0RG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_05 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LD1LB_1LE0LF_1LF---_1RG0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0RD1RB_1RE0RF_1RF---_1LG0RB_0LD0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_06 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0LB_1LB1RE_1RF0RD_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RA0RB_1RB1LE_1LF0LD_1RG0LC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_07 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_0RE0RF_0RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_0LE0LF_0LG0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_08 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LE0RD_0LA0RE_1RD0RG_0LB---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_1RE0LD_0RA0LE_1LD0LG_0RB---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_09 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LG0LD_1LE1LD_1LA0RB_1LC0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RG0RD_1RE1RD_1RA0LB_1RC0LC_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE1RG_1LA1RA_0LA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE1LG_1RA1LA_0RA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_1LE0LA_0LB1LD_1LG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LC_1RE0RA_0RB1RD_1RG0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_13 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RA_1LE0RE_0LA1RG_0LE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LA_1RE0LE_0RA1LG_0RE0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2302_14 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RB_0LD0LE_1RF1LE_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LB_0RD0RE_1LF1RE_1RG0LC_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2302_15 : ~halts (TM_from_str "1RB1LF_1RC0RF_0LD---_1LE1LD_1LF0LE_1RG0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_0RD---_1RE1RD_1RF0RE_1LG0RD_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2302_16 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RG_1RA0LE_---1LA_1LB1LA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LG_1LA0RE_---1RA_1RB1RA_1LC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0RE_0LA1LD_1LA0RD_---1LE_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD0LE_0RA1RD_1RA0LD_---1RE_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_1RE0LB_1LA1RF_1LG0RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_1LE0RB_1RA1LF_1RG0LD_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_19 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RE_1LB0LB_0RF---_1LG0RA_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LE_1RB0RB_0LF---_1RG0LA_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_20 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1LC_1LE0RF_1LA0LD_0RC1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1RC_1RE0LF_1RA0RD_0LC1LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_21 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LC_0RE1LF_1RE0RA_1LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RC_0LE1RF_1LE0LA_1RA0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_22 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LE1LD_1LC1LE_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RE1RD_1RC1RE_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_23 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2302_24 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE1LD_1LB1LC_1RA0LA_0LD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE1RD_1RB1RC_1LA0RA_0RD1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
