(* CTL7D_5203.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5203) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5203_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5203_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE1LB_0RC0RA_1LC1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RC_1LE1RB_0LC0LA_1RC1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LG1LD_0LE---_0RA1LF_0LB0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RG1RD_0RE---_0LA1RF_0RB0RG_1LE0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LE0LD_0LC---_0LF0RA_1LA1LF_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_0RE0RD_0RC---_0RF0LA_1RA1RF_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_04 : ~halts (TM_from_str "1RB0RG_1LC1LB_0LE1LD_0LB---_1LF1RA_0RA0RE_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0RE1RD_0RB---_1RF1LA_0LA0LE_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1LB_1RA0LC_0RA0LF_1RD1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1RB_1LA0RC_0LA0RF_1LD1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_0LA0LE_0RG1LD_0LB---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_0RA0RE_0LG1RD_0RB---_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_08 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB1RA_1LF1LE_0LD0LF_0LA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB1LA_1RF1RE_0RD0RF_0RA0RD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_09 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LB0LD_1RE0LA_0RF1RA_---1RE_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RB0RD_1LE0RA_0LF1LA_---1LE_1RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD---_1LE0RD_1LF0LB_1RA0LD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD---_1RE0LD_1RF0RB_1LA0RD_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_11 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD1RB_1LE0RA_1LF0LE_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD1LB_1RE0LA_1RF0RE_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_12 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_1LE1RD_0RD0LA_0RD1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1RD_1RE1LD_0LD0RA_0LD1RG_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD0RF_1LE0LG_1RA1LD_1LE0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD0LF_1RE0RG_1LA1RD_1RE0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RF_1LE0LG_0LA1LD_1LA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LF_1RE0RG_0RA1RD_1RA1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_15 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RF0LD_0LE---_1RF1LG_1RG1RC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB0LC_1LF0RD_0RE---_1LF1RG_1LG1LC_1LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LD1LC_1LE0LE_1RB1LF_0LG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RD1RC_1RE0RE_1LB1RF_0RG1RF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_17 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA0RA_1LE1RF_0LB1LA_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA0LA_1RE1LF_0RB1RA_0LG0RC_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_18 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LA0RA_1LE0RF_0LD0LB_1RG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0RA0LA_1RE0LF_0RD0RB_1LG1RE_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_19 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_0RB0LC_0RA0LG_0RE1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0RE0RD_0LB0RC_0LA0RG_0LE1LB_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_20 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1LF_0RE0LD_1LF0LA_1LD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1RF_0LE0RD_1RF0RA_1RD1LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5203_21 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RB_1LE0LF_0LA0LD_---0LG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD1LB_1RE0RF_0RA0RD_---0RG_0LC0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_22 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LB0LF_1RD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RB0RF_1LD1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_23 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LB1RF_1LF0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RB1LF_1RF0LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5203_24 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LF0RF_1RD1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RF0LF_1LD1RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
