(* CTL7D_4260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_00 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD1RC_1LE1LA_1LA0RF_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD1LC_1RE1RA_1RA0LF_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_01 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA0LF_---0RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA0RF_---0LG_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_02 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_1RE0LA_1LA0RD_0LC1LE_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RG_1LE0RA_1RA0LD_0RC1RE_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_03 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LA_1RE0LE_0LG1LA_1RD1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0RA_1LE0RE_0RG1RA_1LD1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4260_04 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0LC_1LE0LA_1RB0LD_1LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0RC_1RE0RA_1LB0RD_1RG0LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4260_05 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RG_0LE1RA_0RF1LE_1RB1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LG_0RE1LA_0LF1RE_1LB1RC_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_06 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD1RB_1LE1LC_0RC1LA_0LG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_0RD1LB_1RE1RC_0LC1RA_0RG0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_08 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RA_1RE0LE_1LA---_1LA0LA_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LA_1LE0RE_1RA---_1RA0RA_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_09 : ~halts (TM_from_str "1RB1LF_1LC---_1RE0LD_1LC1RG_0RF0RC_1LG0LC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LE0RD_1RC1LG_0LF0LC_1RG0RC_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RF1RD_1LB1RE_0LF1RD_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LF1LD_1RB1LE_0RF1LD_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LB0RE_1RD0LF_1LG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RB0LE_1LD0RF_1RG1LC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4260_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0RD_0LE1RE_1LA0RE_0LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE0LD_0RE1LE_1RA0LE_0RA1RG_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RB0LA_0LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_1LB0RA_0RG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_0LA0LG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_0RA0RG_0LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_16 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG1LD_1LA1LB_1RG0RA_0LC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG1RD_1RA1RB_1LG0LA_0RC---_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4260_17 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA1LG_1RF---_1RC0RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA1RG_1LF---_1LC0LA_1LF0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_18 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LF0LD_0LE---_1LB0RB_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RF0RD_0RE---_1RB0LB_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_19 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LB_0RF0RE_1RD---_1LG0LC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RB_0LF0LE_1LD---_1RG0RC_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4260_20 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD0RB_---1LE_1LG0LF_0LG1LA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0RD0LB_---1RE_1RG0RF_0RG1RA_0LB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_21 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1RE0RA_0LB---_0LG1LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LB_1LE0LA_0RB---_0RG1RB_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_22 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD---_1RE0RB_1LF0RG_1LG0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD---_1LE0LB_1RF0LG_1RG0RF_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_23 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1RE0RC_1LC---_1LA1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1LE0LC_1RC---_1RA1RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4260_24 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1RA_1RE0LD_0LA0RB_1LE1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1LA_1LE0RD_0RA0LB_1RE1RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
