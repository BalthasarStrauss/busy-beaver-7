(* CTL7D_6721.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6721) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0RF0LE_1LG0LC_0RD1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_0LF0RE_1RG0RC_0LD1LE_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_01 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LD_0LE1LG_1RF---_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RD_0RE1RG_1LF---_0LF0LB_0RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_02 : ~halts (TM_from_str "1RB0LA_1LC0RC_0LG1LD_1RE---_1LC1RF_1LF0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0RG1RD_1LE---_1RC1LF_1RF0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_03 : ~halts (TM_from_str "1RB0LA_1LC0RC_0LG1LD_1RE---_1LG1RF_1LF0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_0RG1RD_1LE---_1RG1LF_1RF0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_1RE0LA_1RF0LG_0LB0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_1LE0RA_1LF0RG_0RB0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1RE---_0LC1RF_1LB0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1LE---_0RC1LF_1RB0LB_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_06 : ~halts (TM_from_str "1RB0LA_1LC0RG_---1LD_1RE---_1LG1RF_1LF0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_---1RD_1LE---_1RG1LF_1RF0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_07 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RE_0LF0LC_---1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LE_0RF0RC_---1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_08 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_0RE1RF_1LF0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_0LE1LF_1RF0RC_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_09 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RG1LD_0RE1LA_---1RF_1RA0RC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LG1RD_0LE1RA_---1LF_1LA0LC_1LF0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LD0LB_0RE---_0RE1RF_1LF0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RD0RB_0LE---_0LE1LF_1RF0RG_0RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_11 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LG0LD_0LE---_1LA0LC_0RF0RB_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RG0RD_0RE---_1RA0RC_0LF0LB_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_12 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RE_0RE0LD_1RF0RA_1LG0RD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LE_0LE0RD_1LF0LA_1RG0LD_0RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_13 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0LF_1LE0LE_1RF---_0RG1LA_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB0RF_1RE0RE_1LF---_0LG1RA_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6721_14 : ~halts (TM_from_str "1RB0LA_1RC0RB_1RD0LD_1LE0RE_1RA0LF_0LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_1LD0RD_1RE0LE_1LA0RF_0RG0RD_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_15 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD1LB_0RG0LE_1LA1LF_1RG---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD1RB_0LG0RE_1RA1RF_1LG---_0RB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_16 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LE_1LE0LD_1RB1LA_1RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RE_1RE0RD_1LB1RA_1LG---_0RB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_17 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0LF_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0RF_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6721_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_0RE0LA_1LF1LC_1LE1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_0LE0RA_1RF1RC_1RE1RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6721_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD0LG_1LG0LE_0LF0LE_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RD0RG_1RG0RE_0RF0RE_1LG---_0LG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RE_1LA0LC_0LD---_1RG0LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LE_1RA0RC_0RD---_1LG0RF_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_21 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD1LD_0LE0LF_1RA0RG_0LA1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LD1RD_0RE0RF_1LA0LG_0RA1RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_22 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_1LE0LG_0RF0RE_1RA0LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_1RE0RG_0LF0LE_1LA0RF_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6721_23 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LA0RD_1RE0LD_0RC1RG_1RC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RA0LD_1LE0RD_0LC1LG_1LC0RA_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6721_24 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD0RA_1LE1LD_1RF1LA_---1RG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD0LA_1RE1RD_1LF1RA_---1LG_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
