(* CTL7D_4178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RD1RA_1RB1LE_1RF1LD_---0LA_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LD1LA_1LB1RE_1LF1RD_---0RA_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_01 : ~halts (TM_from_str "1RB1LD_1LC1LC_0RD0LC_0LE0LF_1LF1RE_1RG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RC_0LD0RC_0RE0RF_1RF1LE_1LG1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LD0LC_1RD1LB_---1LF_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RD0RC_1LD1RB_---1RF_1RC1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA0LD_0LE0LG_1RF1LE_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA0RD_0RE0RG_1LF1RE_0LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_04 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LG_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RG_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_1LE0LA_1RF0LE_0RG0RC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_1RE0RA_1LF0RE_0LG0LC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0RB_0LE0LF_0LA1LE_0RG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0LB_0RE0RF_0RA1RE_0LG---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LC0LA_---0RF_1LG0RC_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RC0RA_---0LF_1RG0LC_1RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0LC_1LE0RE_1LF1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0RC_1RE0LE_1RF1RF_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_---0LE_1LC1LG_0LC0RE_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_---0RE_1RC1RG_0RC0LE_1LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RA_0RE0LE_1LC1LC_1RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LA_0LE0RE_1RC1RC_1LG1LB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_0RF1RB_0LC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_0LF1LB_0RC0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RG_---1LE_0LF0LA_0RG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LG_---1RE_0RF0RA_0LG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1RE0LF_1LA0RA_0LB0LD_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1LE0RF_1RA0LA_0RB0RD_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4178_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LC1LB_1LA0RC_0LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_0RC1RB_1RA0LC_0RG0LA_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_15 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_0LE0LB_1RG0LA_1LF1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1LD0LC_0RE0RB_1LG0RA_1RF1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_16 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA1LD_---0RE_0RF1RE_1LG0LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA1RD_---0LE_0LF1LE_1RG0RB_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_1RG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_1LG0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD---_1RE0LF_1LA0RA_1RG0LD_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1LD---_1LE0RF_1RA0LA_1LG0RD_0RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_19 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA1LB_1LA0LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA1RB_1RA0RD_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_20 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD0RF_1LA0RE_1RG0LF_1RA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD0LF_1RA0LE_1LG0RF_1LA0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_21 : ~halts (TM_from_str "1RB1LE_0LC---_0RA1RD_1LA1RF_1LF0RF_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LA1LD_1RA1LF_1RF0LF_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4178_22 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1RD_1LE0RG_0LG0LF_1RA1LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1LD_1RE0LG_0RG0RF_1LA1RF_1LC1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_23 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_0LA0LC_0LF1LD_1LA0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_0RA0RC_0RF1RD_1RA0RF_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4178_24 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RF0LD_0RE0RA_1LF0LC_1LA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1LF0RD_0LE0LA_1RF0RC_1RA1LF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
