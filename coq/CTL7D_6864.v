(* CTL7D_6864.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6864) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RC1LD_1RE0LG_1LC1RF_1LF0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LC1RD_1LE0RG_1RC1LF_1RF0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_01 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0LG0RE_0RE1RF_1LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_0RG0LE_0LE1LF_1RF0RC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0RF0LE_1LG0LC_0RF1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_0LF0RE_1RG0RC_0LF1LE_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RE1RF_1LG0RG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LE1LF_1RG0LG_0RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_04 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1RC---_1LE0RF_1LG1RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1LC---_1RE0LF_1RG1LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6864_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD1RD_0LF1LB_1RF0RC_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD1LD_0RF1RB_1LF0LC_1RA1LG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LC_1LE1RA_0RB0RG_---1RE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RC_1RE1LA_0LB0LG_---1LE_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_07 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD1LD_1RE1LA_1LC1RF_1LF0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD1RD_1LE1RA_1RC1LF_1RF0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_08 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RF1LD_0LE---_1RC1LA_1LD0RB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LF1RD_0RE---_1LC1RA_1RD0LB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_09 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RG_0RF0LC_0RF0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LG_0LF0RC_0LF0LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6864_10 : ~halts (TM_from_str "1RB0LA_1LC1LE_0LF0RD_1RF0RE_1LC1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_0RF0LD_1LF0LE_1RC1LC_1RA1LG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_11 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0LD_0LE---_1RF0RF_0RG0LC_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_1RA0RD_0RE---_1LF0LF_0LG0RC_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6864_12 : ~halts (TM_from_str "1RB0LA_1LC1LF_0LE0RD_1RE0RB_1LA1RG_0RE1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_0RE0LD_1LE0LB_1RA1LG_0LE1LC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_13 : ~halts (TM_from_str "1RB0LA_1LC1RC_0LF0LD_1RE---_0RE0RB_1LA0LG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_0RF0RD_1LE---_0LE0LB_1RA0RG_0RD0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_0RB1RC_1RA1LF_1RE1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_0LB1LC_1LA1RF_1LE1RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_15 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_1LD1RC_1RA1LF_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_1RD1LC_1LA1RF_0RD1RG_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_16 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_1RB0LF_1LE0RB_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_1LB0RF_1RE0LB_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_17 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LG0LD_0LE---_1LA0LC_0RF0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RG0RD_0RE---_1RA0RC_0LF0LB_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_18 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD0LE_1RE0LC_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1RD0RE_1LE0RC_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_19 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD0RE_1RE1RG_1LA1RA_0LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD0LE_1LE1LG_1RA1LA_0RB1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_20 : ~halts (TM_from_str "1RB0LA_1RC1LA_1LD1RD_1RF1LE_1LG0RF_1LE0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1RD1LD_1LF1RE_1RG0LF_1RE0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_21 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0LE_1RE0RC_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0RE_1LE0LC_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6864_22 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6864_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_0RE0LA_1LF1LC_1LE1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_0LE0RA_1RF1RC_1RE1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6864_24 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0LF_1RF0LE_1LG0LD_0RF1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0RF_1LF0RE_1RG0RD_0LF1RA_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
