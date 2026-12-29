(* CTL7D_6514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_00 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RE0RA_1LB---_0LG1RF_0RG1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0LE0LA_1RB---_0RG1LF_0LG1LG_0LA1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_01 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RD1RA_1LE1RC_0LF---_1LB0RD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LD1LA_1RE1LC_0RF---_1RB0LD_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_02 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_0LE0RC_1LF1LE_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_0RE0LC_1RF1RE_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RF_1LE1RE_0LA0RD_1RG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0LF_1RE1LE_0RA0LD_1LG---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0LC_0LE0LE_1RG1LF_0LC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0RC_0RE0RE_1LG1RF_0RC0LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_06 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_1RB0RE_0RC0LC_1LG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD0RB_1LB0LE_0LC0RC_1RG0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LE1RD_0RB1RD_1LA1LB_0LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RE1LD_0LB1LD_1RA1RB_0RC0RG_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0RD_1RB1RE_1LA1RG_0LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0LD_1LB1LE_1RA1LG_0RE0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LE_0RF1LE_---0RA_1LG0RC_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0RE_0LF1RE_---0LA_1RG0LC_1RB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_10 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE0RD_1LB0RC_1RD0LF_1RD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE0LD_1RB0LC_1LD0RF_1LD0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1LD1RE_1RA1RF_1LC0LE_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1RD1LE_1LA1LF_1RC0RE_0RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_12 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0RF0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0LF0RA_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6514_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RE_0RF1LB_1LE0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LE_0LF1RB_1RE0LA_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_14 : ~halts (TM_from_str "1RB0LG_1LC1LC_---0LD_1LE0RF_1RF0LE_1LA0RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_---0RD_1RE0LF_1LF0RE_1RA0LD_1LA1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RF0LD_1LE0RE_1LB1RD_0LG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0LF0RD_1RE0LE_1RB1LD_0RG1LA_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_16 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LD_1LB1RF_1RD0LC_0RA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RD_1RB1LF_1LD0RC_0LA0LG_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_17 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1LD_1RE0LC_0RG1RF_1LE1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1RD_1LE0RC_0LG1LF_1RE1LA_---1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_18 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD---_0RG1RE_1LE1LF_1LD0LD_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD---_0LG1LE_1RE1RF_1RD0RD_0RC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_19 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD1RE_1LC0LA_0RA0LF_---1LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD1LE_1RC0RA_0LA0RF_---1RG_1RC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_20 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RD0LC_0RE---_0RF1RE_1RG0LG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RF_1LD0RC_0LE---_0LF1LE_1LG0RG_1RB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_21 : ~halts (TM_from_str "1RB0RC_0LC1LG_1LA0LD_0RE1LF_0RF---_1LB0RC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RG_1RA0RD_0LE1RF_0LF---_1RB0LC_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_22 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RD1LC_---0RE_1LF0RA_1LG0LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LD1RC_---0LE_1RF0LA_1RG0RE_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6514_23 : ~halts (TM_from_str "1RB0RC_0RC1RG_0LD1RB_1LE0RF_1LB0LF_1LB---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_0RD1LB_1RE0LF_1RB0RF_1RB---_0LD0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6514_24 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD0RA_1RB1LE_0LD1RF_---0LB_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0RD0LA_1LB1RE_0RD1LF_---0RB_1RF0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
