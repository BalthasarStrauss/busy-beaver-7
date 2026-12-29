(* CTL7D_6695.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6695) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RG_0RE0RA_1LF1RF_0LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LG_0LE0LA_1RF1LF_0RA0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6695_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0LG_1LE0LD_1LA0LC_0RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0RG_1RE0RD_1RA0RC_0LB0RE_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6695_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1LE1RE_0RF1LB_1LG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_1RE1LE_0LF1RB_1RG0LA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE1RD_---0LE_1LA0RB_1LG0LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE1LD_---0RE_1RA0LB_1RG0RF_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD---_1LE1RG_1LA0LE_1LG0LF_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD---_1RE1LG_1RA0RE_1RG0RF_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RE_0LE---_0LA1RE_1LA1LF_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LE_0RE---_0RA1LE_1RA1RF_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6695_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RD_1LE1RA_---1LF_1LG0RB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LD_1RE1LA_---1RF_1RG0LB_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6695_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RE_0RF1LB_1LD0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LE_0LF1RB_1RD0LA_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6695_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LE---_1LA1LB_1LB0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_1RE---_1RA1RB_1RB0LG_1RE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_10 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RF_0LA1LE_0LA1LB_1RA1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD1LF_0RA1RE_0RA1RB_1LA1LC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_11 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD0LG_1LE0LC_0RF1LF_0LC1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD0RG_1RE0RC_0LF1RF_0RC1LA_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6695_12 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LG_0LE1LC_1LF1LD_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RG_0RE1RC_1RF1RD_1LA0RE_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_13 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RC_1RA0LE_0RC0LB_---1LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD0LC_1LA0RE_0LC0RB_---1RG_0RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_14 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RB1RD_0RE1LA_1LF0RG_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LB1LD_0LE1RA_1RF0LG_1RA0RF_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_15 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD1LB_0LF0RE_---0RA_1RF1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD1RB_0RF0LE_---0LA_1LF1RG_0RF1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_16 : ~halts (TM_from_str "1RB0RC_1LC0RB_0RD1RA_1LD0LE_1LF---_1LG0LF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0LD1LA_1RD0RE_1RF---_1RG0RF_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_17 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1RA1LG_0RF---_1RC0RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1LA1RG_0LF---_1LC0LA_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_18 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RE0LD_0LB1LD_1RA0LF_1LE1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LE0RD_0RB1RD_1LA0RF_1RE1RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_19 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0LD_0RE1RG_0LC1RF_1RA0RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD0RD_0LE1LG_0RC1LF_1LA0LA_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_20 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG0RD_1RE0LE_1LD0LF_1RB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LG0LD_1LE0RE_1RD0RF_1LB0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_21 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RF1LD_1RA1LB_1RF---_1RG0LC_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1LF1RD_1LA1RB_1LF---_1LG0RC_1RC0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_22 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RB_1LE0LA_0LF0LD_1LA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LB_1RE0RA_0RF0RD_1RA0RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0LC_1RA0LC_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0RC_1LA0RC_0LA1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6695_24 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_0RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_0LG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
