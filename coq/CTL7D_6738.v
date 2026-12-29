(* CTL7D_6738.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6738) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_00 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LE_1LD1LE_1LE0LF_0RG1RF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0RE_1RD1RE_1RE0RF_0LG1LF_0RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_01 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RA_1LB1RE_---1LF_1LE0LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1LA_1RB1LE_---1RF_1RE0RA_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_02 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD1RE_0LE1LC_0RB0LF_---1LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LC_1RD1LE_0RE1RC_0LB0RF_---1RG_1RA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_03 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD0RE_0LF0LC_1LC1RB_1LG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD0LE_0RF0RC_1RC1LB_1RG0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6738_04 : ~halts (TM_from_str "1RB0RC_1RC1RG_0RD0LF_1RE1LA_1LA1LE_1LE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0LD0RF_1LE1RA_1RA1RE_1RE---_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_05 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RD1LB_1RA1RF_1LD1LC_1RG0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_1LD1RB_1LA1LF_1RD1RC_1LG0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_06 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1LE_0LE---_1RA1LF_0LG0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD1RE_0RE---_1LA1RF_0RG0LB_0LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_07 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1RF_0LC1LE_0RB0LB_0RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1LF_0RC1RE_0LB0RB_0LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_08 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1RF_0LF1LE_0RB0LB_1RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1LF_0RF1RE_0LB0RB_1LA0LG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1RA_0RE0LG_1LF0RF_0LG1RC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1LA_0LE0RG_1RF0LF_0RG1LC_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_10 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA1RA_0RE0RG_0RF0LF_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA1LA_0LE0LG_0LF0RF_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6738_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RD0LB_1RA1LE_0LF0LC_0LG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LD0RB_1LA1RE_0RF0RC_0RG1RF_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_0RA1RG_1LF1RA_1RE0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RE0RD_0LA1LG_1RF1LA_1LE0RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_---0LD_1RE1LD_1RA0LF_1LG1LE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_---0RD_1LE1RD_1LA0RF_1RG1RE_0LC1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_0LE0RF_1RF---_0RA0LB_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_0RE0LF_1LF---_0LA0RB_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6738_15 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD1LB_0RE1RA_1LC1RF_---1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD1RB_0LE1LA_1RC1LF_---1LA_0RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6738_16 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB0RF_1LE1RC_0LB0RG_1RE0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RB0LF_1RE1LC_0RB0LG_1LE0LB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6738_17 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA1LF_0RG1RE_1LC1RA_0LC1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA1RF_0LG1LE_1RC1LA_0RC1RD_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_18 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD1RE_1RG1LC_0RB0LF_1LC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD1LE_1LG1RC_0LB0RF_1RC0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_19 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD0LE_1RF0LC_0RB1RE_1RA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD0RE_1LF0RC_0LB1LE_1LA1LD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_20 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LC1LA_0LG0LE_1RF0RG_0RE---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RC1RA_0RG0RE_1LF0LG_0LE---_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_21 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LC1LA_0LG1LE_1RF0RG_---0RE_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RC1RA_0RG1RE_1LF0LG_---0LE_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6738_22 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RE_1LA1LC_1LE1RF_0RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LE_1RA1RC_1RE1LF_0LG0RD_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_23 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RD1LB_1RA1RG_0RB0RB_1RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_0LD1RB_1LA1LG_0LB0LB_1LC0RB_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6738_24 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RD1LB_1RA1RG_0RB0RD_1RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_0LD1RB_1LA1LG_0LB0LD_1LC0RB_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
