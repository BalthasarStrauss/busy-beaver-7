(* CTL7D_5421.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5421) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5421_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD0LB_0RE0RA_1LA1RF_1RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD0RB_0LE0LA_1RA1LF_1LG0RD_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5421_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_0LD1RF_0RB1LE_0RE1LC_---1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0RD1LF_0LB1RE_0LE1RC_---1LG_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_02 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RE0RD_1LB1RA_1RC0RF_0RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LE0LD_1RB1LA_1LC0LF_0LG---_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RF1LD_1RB0LG_1LA0RC_1RD0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1LF1RD_1LB0RG_1RA0LC_1LD0LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5421_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RE_1RE0RF_1RF---_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LE_1LE0LF_1LF---_0RG0LG_0RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE1LE_1LF1LE_0RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE1RE_1RF1RE_0LC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5421_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_0LD---_1LD1LA_1RA1RF_1RG1RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0RD---_1RD1RA_1LA1LF_1LG1LB_0RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_07 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD1RA_1LE1RE_0LF0LA_1LG---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_0LD1LA_1RE1LE_0RF0RA_1RG---_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_08 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE1LE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE1RE_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_09 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RG_1LE1RE_1LF1LE_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LG_1RE1LE_1RF1RE_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE1LD_0LC0LG_0RF0RC_1RB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LE1RD_0RC0RG_0LF0LC_1LB0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5421_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0LB1LE_1LF0RB_---0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_0RB1RE_1RF0LB_---0RG_0LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LB_1LE1RD_0RF0RB_1LG0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RB_1RE1LD_0LF0LB_1RG0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RF_1RE1RB_1LF1LA_0RB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LF_1LE1LB_1RF1RA_0LB1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LA---_1RG1LF_0RC1LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RA---_1LG1RF_0LC1RE_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5421_15 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0RE_0LG0LC_0RF---_1RA1RC_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD0LE_0RG0RC_0LF---_1LA1LC_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5421_16 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0LA_1RE0RE_1RF0LC_1LB0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0RA_1LE0LE_1LF0RC_1RB0LG_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_17 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RC_0LE0LB_0LF1RC_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LC_0RE0RB_0RF1LC_1RG1LA_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_18 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD0RG_1LE0LA_0LF---_0LA0RD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0LD0LG_1RE0RA_0RF---_0RA0LD_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_19 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RE1RA_1RF0RA_0RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LE1LA_1LF0LA_0LG0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD1RB_1LE1RF_0LA1LE_---1RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD1LB_1RE1LF_0RA1RE_---1LG_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_21 : ~halts (TM_from_str "1RB0LC_1RC---_1LC0LD_0RG1LE_1LF0LE_1RG1RA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RC0RD_0LG1RE_1RF0RE_1LG1LA_1LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_22 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0LD_1LF0RE_---1RF_1LA1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0RD_1RF0LE_---1LF_1RA1LG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD---_1LE1LD_1LA0LB_0RD1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD---_1RE1RD_1RA0RB_0LD1LG_0LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5421_24 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0RD_1RE0LA_0RG0RF_0RB0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA0LD_1LE0RA_0LG0LF_0LB0LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
