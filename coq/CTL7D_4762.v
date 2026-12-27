(* CTL7D_4762.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4762) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_00 : ~halts (TM_from_str "1RB0RF_1LC0LC_---0RD_1RA1LE_1LD1LG_1RC0LD_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_---0LD_1LA1RE_1RD1RG_1LC0RD_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_01 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1LC0LG_0RF0LC_1LA1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1RC0RG_0LF0RC_1RA1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0RD_1LA1LE_0LD1LG_1LD1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0LD_1RA1RE_0RD1RG_1RD1LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_03 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LB1LA_---1RE_0RF0LG_0RB0RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RB1RA_---1LE_0LF0RG_0LB0LE_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LG0LD_1LE0LG_1RA0RE_1RE---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RG0RD_1RE0RG_1LA0LE_1LE---_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_0RG0RE_1LF0LF_1RD0LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_0LG0LE_1RF0RF_1LD0RE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RE_1RA0LE_1LC1LD_1RG0RD_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LE_1LA0RE_1RC1RD_1LG0LD_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD0RF_1RC1LE_1LA0LD_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD0LF_1LC1RE_1RA0RD_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_08 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LB1LD_1RE1RF_---1RA_1LC0RF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LG_1RB1RD_1LE1LF_---1LA_1RC0LF_0LD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1RE0LB_0RD1RC_1LB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1LE0RB_0LD1LC_1RB0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RE_1LE0LC_1RF0LB_1RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LE_1RE0RC_1LF0RB_1LA1LD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_0RD1LE_1LB---_1LF0LF_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0LD1RE_1RB---_1RF0RF_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_12 : ~halts (TM_from_str "1RB0RG_0RC1LG_0LD---_1LE1RE_1LF0LB_1RA1RF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_0RD---_1RE1LE_1RF0RB_1LA1LF_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_13 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RB_0LE1LF_1LF0LD_0RB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LB_0RE1RF_1RF0RD_0LB0RE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_0LE1LE_1LF0LD_1RA0RD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_0RE1RE_1RF0RD_1LA0LD_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4762_15 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_16 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RE1RD_1RA0LF_1LC1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1LE1LD_1LA0RF_1RC1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_17 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1LE0LF_0LF1LE_1RA1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1RE0RF_0RF1RE_1LA1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_18 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_0LE1LE_1LF0LD_1RA0RD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_0RE1RE_1RF0RD_1LA0LD_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_19 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RF_1RA0LE_1LD0LD_1LD---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LF_1LA0RE_1RD0RD_1RD---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_20 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RE_1LE0RB_1LF0LD_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LE_1RE0LB_1RF0RD_1LC1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_---0LE_1RA1LF_1LE0RC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RF_---0RE_1LA1RF_1RE0LC_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_22 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_1RA0LE_1LD0LD_1LG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_1LA0RE_1RD0RD_1RG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4762_23 : ~halts (TM_from_str "1RB1LA_0LC0RA_1RE0LD_1LC1LD_1RG0RF_1RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1LE0RD_1RC1RD_1LG0LF_1LA1LE_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4762_24 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RG_1LF1LE_0RC1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LG_1RF1RE_0LC1LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
