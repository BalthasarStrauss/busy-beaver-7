(* CTL7D_6293.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6293) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LD_1LE0LC_1LF0RB_1RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RD_1RE0RC_1RF0LB_1LA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1LG1LE_0LE1RA_0RB0RF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1RG1RE_0RE1LA_0LB0LF_1RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD0RG_0RE1LA_1LF---_0LF1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD0LG_0LE1RA_1RF---_0RF1LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RE1LD_1LB0LB_1RA0RF_0RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LE1RD_1RB0RB_1LA0LF_0LA0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_04 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RA_1LE0LD_0RB0LF_0LB---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LA_1RE0RD_0LB0RF_0RB---_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_0RA0LE_---1LF_1LD0LF_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_0LA0RE_---1RF_1RD0RF_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6293_06 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD1LG_1LE1RF_0LE1RF_1RC---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD1RG_1RE1LF_0RE1LF_1LC---_1RG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_0RD1LF_1LE---_0LE1RA_1RF1LA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0LD1RF_1RE---_0RE1LA_1LF1RA_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_08 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD0LG_1RE0LF_1RF---_1LA1RC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD0RG_1LE0RF_1LF---_1RA1LC_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_09 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD---_0LD1RA_1LE0RF_0RG0LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD---_0RD1LA_1RE0LF_0LG0RB_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6293_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LD_1RE0LC_0RF1RB_1LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0LB0RD_1LE0RC_0LF1LB_1RG0LG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD0LC_0RE1LG_1LC1RF_0LF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD0RC_0LE1RG_1RC1LF_0RF0LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_12 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_13 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LC0LD_0LD1RA_0RF0RE_1RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RC0RD_0RD1LA_0LF0LE_1LG0RC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD1LE_1LE0RC_0RB0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD1RE_1RE0LC_0LB0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_15 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0LG_1RE0LF_1LE0LA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0RG_1LE0RF_1RE0RA_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_16 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RG_1LD0LE_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD0LG_1RD0RE_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_0LC0LF_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RG_0RC0RF_0LA0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_18 : ~halts (TM_from_str "1RB1LE_1LB0RC_1LA1LD_0LE---_1LF0RG_0RG0LC_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1RA1RD_0RE---_1RF0LG_0LG0RC_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_19 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC0LE_1RF0RG_1RD---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RD1RA_0RC0RE_1LF0LG_1LD---_1LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_20 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_0LD1RA_1RF0RB_1LG1LA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_0RD1LA_1LF0LB_1RG1RA_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_21 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0RB_0LD1RA_0RF0RE_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0LB_0RD1LA_0LF0LE_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_22 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1LB0RG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1RB0LG_0RF0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_23 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RE_1RD1LE_0LF0LA_0RG0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LE_1LD1RE_0RF0RA_0LG0RD_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6293_24 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LB_0RE1RF_1LE0LF_1RC0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RB_0LE1LF_1RE0RF_1LC0RC_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
