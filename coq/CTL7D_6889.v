(* CTL7D_6889.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6889) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RA0LC_0RE1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RE1LD_1LA0RC_0LE1LG_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6889_01 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD0LE_1RE1RB_0LF0RA_1LB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1LD0RE_1LE1LB_0RF0LA_1RB0LG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LE_0RA1LC_1RD0LC_1LE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0RE_0LA1RC_1LD0RC_1RE---_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_03 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RE_1LE---_1LA1LF_1RA0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LE_1RE---_1RA1RF_1LA0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_04 : ~halts (TM_from_str "1RB1RG_0LC0LE_---1LD_1LA0LD_1LD0RF_1RA0RB_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_---1RD_1RA0RD_1RD0LF_1LA0LB_0LE1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_05 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LA1LD_1LA0LC_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RA1RD_1RA0RC_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LC1LD_1LA0LD_1LB0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0RC1RD_1RA0RD_1RB0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_08 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LC_1LE0RA_---0LF_1LC0LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RC_1RE0LA_---0RF_1RC0RB_1RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_10 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1LC_1RE---_0RF0RE_1LG0LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD1RC_1LE---_0LF0LE_1RG0RB_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6889_11 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD0LB_1RG0RA_1LF1LE_1LB---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD0RB_1LG0LA_1RF1RE_1RB---_0RC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6889_12 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_0LE1RB_1LF1LG_1RF0RE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---0RD_0RE1LB_1RF1RG_1LF0LE_0RB0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_13 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RD0LC_1RE0LF_0RA0RB_0LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LD0RC_1LE0RF_0LA0LB_0RD1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6889_14 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0LE_0RA0LC_1LF0RF_1RC1LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0RE_0LA0RC_1RF0LF_1LC1RD_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6889_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RE_1LB1LD_1RF0RE_0RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LE_1RB1RD_1LF0LE_0LA0LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_16 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1RE0RE_1LB1LF_1LB0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1LE0LE_1RB1RF_1RB0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_17 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RA_1RE0RE_1LB0LB_1LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LA_1LE0LE_1RB0RB_1RB1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0LB_1LF0LC_0RB0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RE_1RC0RB_1RF0RC_0LB0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6889_19 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LC_0LE1LD_1RF0RB_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RC_0RE1RD_1LF0LB_1LA0RF_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_20 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RE_1LE1LB_1RA1RF_0RC0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB1LE_1RE1RB_1LA1LF_0LC0RB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_21 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RE_1LE1LB_1RA1RF_0RC0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB1LE_1RE1RB_1LA1LF_0LC0RB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6889_22 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LA_1LC0RE_---0RF_0RC0LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1RA_1RC0LE_---0LF_0LC0RG_0RF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
