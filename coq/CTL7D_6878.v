(* CTL7D_6878.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6878) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD---_1LE1LD_1RF0LD_1RD0RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD---_1RE1RD_1LF0RD_1LD0LG_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RF_1LE0RA_1RA1LC_1LD0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD1LF_1RE0LA_1LA1RC_1RD0RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_02 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_03 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RF1LD_1LE0LD_0LC0LG_1RA0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0LF1RD_1RE0RD_0RC0RG_1LA0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6878_04 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RC1RD_0LB1RE_---1RF_1LG0RA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LC1LD_0RB1LE_---1LF_1RG0LA_0RA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_05 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RG0RD_1RE0RA_1LE0LF_0LB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1LG0LD_1LE0LA_1RE0RF_0RB1LA_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_06 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LE_1LE0RA_1LG1RA_1RE0RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RE_1RE0LA_1RG1LA_1LE0LE_1LC0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_07 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LB0LE_---0RF_1RA1RG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RB0RE_---0LF_1LA1LG_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD1RA_1LE1LD_1LB1RE_1RG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD1LA_1RE1RD_1RB1LE_1LG0LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_09 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1LD_0LB0RA_1LB0RG_0RE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD1RD_0RB0LA_1RB0LG_0LE1LF_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_10 : ~halts (TM_from_str "1RB0RF_1LB0RC_---1LD_0RE0RA_1RF1RD_1LG0LF_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_---1RD_0LE0LA_1LF1LD_1RG0RF_1LE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RA_0RE0RB_1RB1RE_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1LA_0LE0LB_1LB1LE_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LG1LE_1RB1RE_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RG1RE_1LB1LE_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6878_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RG1LD_1LE1LD_0LF0RG_1RC0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LG1RD_1RE1RD_0RF0LG_1LC0RC_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0LC0LE_1LC0LA_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LA0RD_0RC0RE_1RC0RA_1LC0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_15 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0LD_1LA1LG_---1RD_0RC1RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA0RD_1RA1RG_---1LD_0LC1LC_1RF1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6878_16 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LD0LB_1LE1RB_1RA---_0RG0RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RD0RB_1RE1LB_1LA---_0LG0LA_1RD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_0RE0RF_0LC---_1RG0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_0LE0LF_0RC---_1LG0RB_0LD0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_18 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LD1LB_1RE0LG_0RA---_0RC1RA_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RD1RB_1LE0RG_0LA---_0LC1LA_0LG1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_19 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD1LB_---1RE_1RA0RC_0RA0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD1RB_---1LE_1LA0LC_0LA0RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_20 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD0RD_0RA1LE_1LF0LE_0LD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD0LD_0LA1RE_1RF0RE_0RD1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_21 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1LE0LE_1LA0LD_0RB---_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LG_1RE0RE_1RA0RD_0LB---_1LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_22 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LE1RA_1LC0LF_0RD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RE1LA_1RC0RF_0LD0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6878_23 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0LD_1RA0LE_0RC1LD_1LE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0RD_1LA0RE_0LC1RD_1RE0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6878_24 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0LE_1LE0LC_1RD1LF_1RA0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0RE_1RE0RC_1LD1RF_1LA0LG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
