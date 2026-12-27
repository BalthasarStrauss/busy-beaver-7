(* CTL7D_2695.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2695) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RB_0LF0RE_---1LC_0LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LB_0RF0LE_---1RC_0RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_01 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RF_---1LE_1RC0LB_1RB0RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_1RD0LF_---1RE_1LC0RB_1LB0LG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD1RA_1RE0LD_1RF---_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD1LA_1LE0RD_1LF---_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_03 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_1RF1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_1LF1RC_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_04 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE1LD_0LB0LD_0RF0LA_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE1RD_0RB0RD_0LF0RA_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD---_1LE0LB_1RG1LF_0LD1LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD---_1RE0RB_1LG1RF_0RD1RE_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LG_1RE0LD_1LF1RF_1RC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RG_1LE0RD_1RF1LF_1LC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_07 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LE_1LA1LD_0RC0LC_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RE_1RA1RD_0LC0RC_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LE_1LA1RF_0LC0RD_1LC1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RE_1RA1LF_0RC0LD_1RC1LE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_09 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA---_1LG0RA_0RF1RD_1LD0RF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA---_1RG0LA_0LF1LD_1RD0LF_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_10 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LB1LD_1RA0LA_1LF0RB_---1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RB1RD_1LA0RA_1RF0LB_---1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_11 : ~halts (TM_from_str "1RB1RE_0RC1RD_0LD1RG_0LE0RC_0LF1LD_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_0RD1LG_0RE0LC_0RF1RD_1LG1RC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1RF1LE_1RG0LC_1RE0RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1LF1RE_1LG0RC_1LE0LE_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2695_13 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD1LD_1RA1LG_0RD0LB_0LE0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD1RD_1LA1RG_0LD0RB_0RE0LD_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LE1LD_0LE0LC_1RA0RA_1LG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RE1RD_0RE0RC_1LA0LA_1RG1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2695_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD1LB_0RF0RA_0RG1RD_1LC1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD1RB_0LF0LA_0LG1LD_1RC1RC_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_16 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC0LE_1RF1LC_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC0RE_1LF1RC_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_17 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB1LF_1RG1RF_0RC---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB1RF_1LG1LF_0LC---_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2695_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1RC_1RE0LD_0RB0RC_1RG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1LC_1LE0RD_0LB0LC_1LG0RE_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0LB0LE_0RF1RB_0RA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LE0RD_0RB0RE_0LF1LB_0LA---_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_20 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_0RE0LG_1LF1RG_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_0LE0RG_1RF1LG_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_21 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA0LC_---1LB_1RG0RF_0LA1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA0RC_---1RB_1LG0LF_0RA1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_22 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE0RB_1LB1LE_1RF0LE_0RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LE0LB_1RB1RE_1LF0RE_0LG0LD_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_23 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1LB_---1RE_1RG0LF_0LD0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1RB_---1LE_1LG0RF_0RD0LG_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2695_24 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_0RB1LC_1RF0RD_1RC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_0LB1RC_1LF0LD_1LC0RC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
