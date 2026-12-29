(* CTL7D_6451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RG_---0LE_1LA0LB_1RB0RC_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LG_---0RE_1RA0RB_1LB0LC_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_01 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RB0RA_0LE---_1LF1LA_0RC0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0LB0LA_0RE---_1RF1RA_0LC0RG_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_02 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LF1LA_0LE0RB_0LG1LF_1RG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0RF1RA_0RE0LB_0RG1RF_1LG---_1RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6451_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0RE0RF_0LA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RE_1RC0RA_0LE0LF_0RA0LG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1LB_1LE0LF_---0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1RB_1RE0RF_---0RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_05 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD0RC_1RE0LA_1LF1LC_1LF0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD0LC_1LE0RA_1RF1RC_1RF0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_06 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA1RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE0RF_1RB0LG_0RA1LA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD---_0LD1RA_1LE0RF_1RC0RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD---_0RD1LA_1RE0LF_1LC0LG_0LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LC1LD_1LE---_1LF0LF_1LA1RB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0RC1RD_1RE---_1RF0RF_1RA1LB_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_1LE0LD_0RF0LE_0LC0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_1RE0RD_0LF0RE_0RC0LC_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0LE0LD_0RF0LA_1LE0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_0RE0RD_0LF0RA_1RE0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LB_0RA1LE_1RA---_1LA0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RB_0LA1RE_1LA---_1RA0RG_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6451_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LC_0RE1RD_1LE1LA_0RA0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RC_0LE1LD_1RE1RA_0LA0RB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA0LC_0RB0RE_0RE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RF0RD_1RA0RC_0LB0LE_0LE0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_14 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LB1LE_0LD0LF_1RE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RB1RE_0RD0RF_1LE0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_15 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_1LE0LF_0RA1LF_0RA0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_1RE0RF_0LA1RF_0LA0RB_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_16 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1LB0LE_0LE0RF_0RG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_1RB0RE_0RE0LF_0LG---_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF0RE_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF0LE_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_18 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF1RE_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF1LE_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_19 : ~halts (TM_from_str "1RB1RB_1RC1RE_0RD1RB_0LE1RG_1LF---_0LG0LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LE_0LD1LB_0RE1LG_1RF---_0RG0RF_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_20 : ~halts (TM_from_str "1RB1RC_1LA1RB_0RD0RC_0RE0LG_1LF---_0LF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LB_0LD0LC_0LE0RG_1RF---_0RF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_21 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LD1RF_1LE0RD_0LG0LA_1RC0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1RD1LF_1RE0LD_0RG0RA_1LC0RB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_22 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RA1LB_1RF1RE_---1RA_0RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_1LA1RB_1LF1LE_---1LA_0LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_23 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LE1RA_1RE0RD_1LF1LG_1LC1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RE1LA_1LE0LD_1RF1RG_1RC1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6451_24 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_1LA0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_1RA0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
