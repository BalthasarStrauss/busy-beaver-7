(* CTL7D_1008.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1008) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LF0RD_1LA0LE_1LD1LC_---0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RF0LD_1RA0RE_1RD1RC_---0LG_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LF1RA_1LA0LE_0RB1RB_0LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RF1LA_1RA0RE_0LB1LB_0RD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_0LG1LA_1LF0RC_---0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_0RG1RA_1RF0LC_---0RG_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1008_03 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RG0LD_1RA1LF_0LB0RC_1LA1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LG0RD_1LA1RF_0RB0LC_1RA1RB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0LD_0LE1LC_1LA0RA_1RE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---0RD_0RE1RC_1RA0LA_1LE0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LA0LD_1LE0LA_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RA0RD_1RE0RA_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_0LE---_1RE1LB_0LG0RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RB_0RE---_1LE1RB_0RG0LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_0LE---_1RE1LB_1RB0RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RB_0RE---_1LE1RB_1LB0LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_1RE1LG_1LA0RA_0RA1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RD0RB_1LE1RG_1RA0LA_0LA1RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LG0RD_0LB1RE_1LE1LA_1RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RG0LD_0RB1LE_1RE1RA_1LA0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1008_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LG1RA_0RG0LE_1LA1LF_0RD---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RG1LA_0LG0RE_1RA1RF_0LD---_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0LD_1LE0LB_0RD0RA_1RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LB0RD_1RE0RB_0LD0LA_1LG---_1LD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0LC_1LE0LG_1RB0LA_1LA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LD0RC_1RE0RG_1LB0RA_1RA1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA0LD_1LE0RG_0LF0LC_1RA1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA0RD_1RE0LG_0RF0RC_1LA1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA0LD_1LE1LF_1LC---_0RG1LA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA0RD_1RE1RF_1RC---_0LG1RA_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_15 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LB_1RE1LG_0RC0RF_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RB_1LE1RG_0LC0LF_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_16 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE1RA_1LA1LC_0LD0LG_0RB1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE1LA_1RA1RC_0RD0RG_0LB1LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_17 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA0LD_0LE0LG_1LA0RA_1RE0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LA0RD_0RE0RG_1RA0LA_1LE0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_18 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA0LD_1LE0LA_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LA0RD_1RE0RA_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_19 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA1LB_1RF1RE_---0RD_1RA0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LA1RB_1LF1LE_---0LD_1LA0RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_20 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RF1RA_0RG0LE_1LB0LA_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LF1LA_0LG0RE_1RB0RA_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_21 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RF1RD_0LG0LE_0RA1LA_1LE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LF1LD_0RG0RE_0LA1RA_1RE1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_22 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG0LD_0LE0LG_1LA0RA_1RE1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LG0RD_0RE0RG_1RA0LA_1LE1RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_23 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG0LD_0LE1LC_1LA0RA_1RE0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LG0RD_0RE1RC_1RA0LA_1LE0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1008_24 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1LC0LE_1LF1LA_1LA0RD_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1LA_1RC0RE_1RF1RA_1RA0LD_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
