(* CTL7D_6840.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6840) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LE_0RC1LC_0LF---_1LG1LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1RE_0LC1RC_0RF---_1RG1RD_1LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_01 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RG_1LE0LE_1RF1LC_1RA0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LG_1RE0RE_1LF1RC_1LA0LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6840_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1LE1RD_0LF0LG_1LG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RC_1RE1LD_0RF0RG_1RG---_0LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LE0LD_1RA0LC_1RF0RD_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RE0RD_1LA0RC_1LF0LD_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_0LE0RF_1RF1LG_1RA0RG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_---0RD_0RE0LF_1LF1RG_1LA0LG_0RB0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1RC1LE_0LF---_1RG1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_0RD0RB_1LC1RE_0RF---_1LG1RB_1LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_06 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LD1LB_1RA0RE_---0RF_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RD1RB_1LA0LE_---0LF_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6840_07 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_0LG0LE_0LF0LA_0RD1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_0RG0RE_0RF0RA_0LD1RD_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6840_08 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_0LG0LE_0LF0RD_0LC1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_0RG0RE_0RF0LD_0RC1RD_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_09 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1LB_1RB0LE_1RF0LC_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD1RB_1LB0RE_1LF0RC_1LG---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD---_0LE1LD_1LF0LG_1RA1LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD---_0RE1RD_1RF0RG_1LA1RD_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_11 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD---_1RA1LE_0LF1LE_1LD0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD---_1LA1RE_0RF1RE_1RD0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_12 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LA_0LG1LC_1LF0RA_0LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0RA_0RG1RC_1RF0LA_0RB0RF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_13 : ~halts (TM_from_str "1RB0RB_0LB0RC_1RD0LE_1LC0RA_1LF---_0LG1LC_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB0LC_1LD0RE_1RC0LA_1RF---_0RG1RC_1LG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_14 : ~halts (TM_from_str "1RB0RB_0LC0LB_0RA0LD_1LE1RC_0RF1LD_0RG1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_0LA0RD_1RE1LC_0LF1RD_0LG1LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_15 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_1LE1LA_1LF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_1RE1RA_1RF0RE_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_16 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1LG_1LE---_0RG0LF_0RC0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD1RG_1RE---_0LG0RF_0LC0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_17 : ~halts (TM_from_str "1RB0RB_0RC1LE_0LD0RD_1LA0LE_1LC0RF_---1RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_0RD0LD_1RA0RE_1RC0LF_---1LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_18 : ~halts (TM_from_str "1RB0RB_0RC1LE_0LD0RD_1LA0LE_1LC0RF_---1RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_0RD0LD_1RA0RE_1RC0LF_---1LG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_19 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0LF_0LD1LE_1LF0LE_1LA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0RF_0RD1RE_1RF0RE_1RA0RG_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_20 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LF_0LD1LE_1LF0LE_1LA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD0RF_0RD1RE_1RF0RE_1RA---_1RA0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6840_21 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LE_0LE1RB_1LF1LD_1RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RE_0RE1LB_1RF1RD_1LA0RC_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_22 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RE_1LA0LB_1RF---_1LF1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LE_1RA0RB_1LF---_1RF1LG_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_23 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD1LA_1LE0LD_1RF---_0RF1RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD1RA_1RE0RD_1LF---_0LF1LG_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6840_24 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LD1LA_1LG0LE_1RF---_0RF0RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RD1RA_1RG0RE_1LF---_0LF0LC_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
