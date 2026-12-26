(* CTL7D_1546.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1546) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_00 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RD_1LE0LB_0LF0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LD_1RE0RB_0RF0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_01 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RD_1LE0LB_0LF0LD_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LD_1RE0RB_0RF0RD_1RA1RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_02 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RD_1LE0LB_0LF0LD_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LD_1RE0RB_0RF0RD_1RA1RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_03 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RG0RD_1LE0LB_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LG0LD_1RE0RB_0RF0RD_1RA0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_04 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LA1LC_1RE0LF_0RF---_1RA0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1RA1RC_1LE0RF_0LF---_1LA0RG_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_05 : ~halts (TM_from_str "1RB1RD_0LC0RA_1LD1RC_0LF0LE_0LB0LD_1RF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1RD1LC_0RF0RE_0RB0RD_1LF1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_06 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RB0RD_1LE0LB_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LB0LD_1RE0RB_0RF0RD_1RA0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_07 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RB0RD_1LE0LB_0LF0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LB0LD_1RE0RB_0RF0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_08 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RB0RD_1LE0LB_0LF0LD_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LB0LD_1RE0RB_0RF0RD_1RA1RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_09 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RB0RD_1LE0LB_0LF0LD_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LB0LD_1RE0RB_0RF0RD_1RA1RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_10 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RE1LD_1LC1RF_1RB0LF_1LG1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LE1RD_1RC1LF_1LB0RF_1RG1RE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_11 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RG0RD_1LE0LB_0LF0LD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LG0LD_1RE0RB_0RF0RD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_12 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RG1LD_1LE0LD_0RE0LF_1LG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LB_0LG1RD_1RE0RD_0LE0RF_1RG---_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_13 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LD1RC_0RF0LE_1LB0LG_0RA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RD1LC_0LF0RE_1RB0RG_0LA1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_14 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LD1RC_0RF0LE_1LB0LG_0RA1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RD1LC_0LF0RE_1RB0RG_0LA1LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_15 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RA1LA_---0LE_1LF1LE_0LC1LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1LA1RA_---0RE_1RF1RE_0RC1RG_0RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_16 : ~halts (TM_from_str "1RB1RD_0LC0RE_---1LD_1LE1RF_1RD1LG_0RC0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_---1RD_1RE1LF_1LD1RG_0LC0LA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_17 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1LC_1RA0LD_0LE1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_0RD1RC_1LA0RD_0RE1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_18 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1546_19 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA1LD_1LE0RF_0LC0LD_1RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA1RD_1RE0LF_0RC0RD_1LG---_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1546_20 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LB0RD_1RC0LG_---1RF_1LA1RA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1RB0LD_1LC0RG_---1LF_1RA1LA_1RF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_21 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RA1LC_1RE0LF_0RF1RG_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1LA1RC_1LE0RF_0LF1LG_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_22 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RC1RD_0LB0RA_1RF---_1LG1LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1LC1LD_0RB0LA_1LF---_1RG1RF_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_23 : ~halts (TM_from_str "1RB1RD_0LC0RF_---0RD_1LE0LB_0LF0LA_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_---0LD_1RE0RB_0RF0RA_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1546_24 : ~halts (TM_from_str "1RB1RD_0LC0RF_0LD0RC_1LE---_1RA0LE_1RG1RB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0RD0LC_1RE---_1LA0RE_1LG1LB_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
