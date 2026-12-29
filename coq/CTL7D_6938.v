(* CTL7D_6938.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6938) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_00 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0RE_0RD1RA_0LF---_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1LD0LE_0LD1LA_0RF---_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6938_01 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC1RG_0RA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC1LG_0LA1RF_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_02 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RE1RA_1LD0RB_0RF---_0RG0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LE1LA_1RD0LB_0LF---_0LG0RG_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_03 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0RG0RE_---0RF_0RC0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0LG0LE_---0LF_0LC0RC_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_04 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LA0RF_1LE1LB_0LA0LD_1RG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0RA0LF_1RE1RB_0RA0RD_1LG0LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LC1LA_0RC0LE_0LD1RF_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RC1RA_0LC0RE_0RD1LF_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_06 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0LF0RE_---0RF_0RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0RF0LE_---0LF_0LC0RD_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_07 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RB0RE_---0RF_0RC1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LB0LE_---0LF_0LC1RD_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_08 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_1LC0RE_---0RF_0RC0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_1RC0LE_---0LF_0LC0RG_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_09 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_1LG0RE_---0RF_0RC0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_1RG0LE_---0LF_0LC0RD_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LC1LA_0LF0RE_---0RF_0RC0LD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RC1RA_0RF0LE_---0LF_0LC0RD_1LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_0RG0RF_0RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_0LG0LF_0LC0RE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_12 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_---1LF_0RF0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_---1RF_0LF0LG_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_13 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LD0RF_1LE0LA_1RA0LE_0RG---_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_0RD0LF_1RE0RA_1LA0RE_0LG---_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_14 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LE0LD_1RA1RC_1RD0LE_0RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RE0RD_1LA1LC_1LD0RE_0LG---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_15 : ~halts (TM_from_str "1RB1RE_0RC---_1LC1LD_0RE0LF_1LC1RA_0RE0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RC1RD_0LE0RF_1RC1LA_0LE0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_16 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LA1LD_1LC1RA_0RE0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RF_0RA1RD_1RC1LA_0LE0RG_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_17 : ~halts (TM_from_str "1RB1RE_0RC1LD_0RD---_1RE1RG_1LB0LF_1RD0LA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_0LD---_1LE1LG_1RB0RF_1LD0RA_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_18 : ~halts (TM_from_str "1RB1RE_1LC1LD_1LC1LA_1RC1RD_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1RC1RA_1LC1LD_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_19 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE1LD_0LC1LF_1RA0LA_1RB0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE1RD_0RC1RF_1LA0RA_1LB0LC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_20 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_1RG1LB_1LF1RD_1RC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_1LG1RB_1RF1LD_1LC1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6938_21 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RF_1LD1LE_1RC0LE_1RE1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_0LD0LF_1RD1RE_1LC0RE_1LE1LA_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_22 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1RA0LE_1LB1LC_1RG0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LC_1LA0RE_1RB1RC_1LG0LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_23 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1LC1RE_1RA1LF_0RG0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_1RC1LE_1LA1RF_0LG0LA_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6938_24 : ~halts (TM_from_str "1RB1RF_0LC0RC_0LE1RD_1RE---_1LF0RG_1RA0LB_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0RE1LD_1LE---_1RF0LG_1LA0RB_0LF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
