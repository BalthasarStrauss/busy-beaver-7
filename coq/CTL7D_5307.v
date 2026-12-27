(* CTL7D_5307.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5307) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5307_00 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_1LB1RE_0RF0RD_1RG0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RD_1RB1LE_0LF0LD_1LG0LD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_01 : ~halts (TM_from_str "1RB---_1LC0LD_0LF0LD_1RE---_0RE0RB_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RF0RD_1LE---_0LE0LB_0RF1RG_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RB_0RE1LF_1LB1RE_1LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0LB_0LE1RF_1RB1LE_1RG0RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_03 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_0LF---_1RE1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_0RF---_1LE1LG_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_0LF---_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_0RF---_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RF0RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LF0LB_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LF0RG_1RE---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RF0LG_1LE---_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_07 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1RF---_0RF0RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1LF---_0LF0LB_------") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_08 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1RF---_0RG0RB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1LF---_0LG0LB_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LG_1RF---_0RF0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RG_1LF---_0LF0LB_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_10 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0RD_1LE0LD_1RF---_0RF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG0LD_1RE0RD_1LF---_0LF0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_11 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1LD_1LE0LD_1RF---_0RF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG1RD_1RE0RD_1LF---_0LF0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5307_12 : ~halts (TM_from_str "1RB---_1LC0LE_0RG1LD_1RB0LC_1LF0RE_1LB---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LG1RD_1LB0RC_1RF0LE_1RB---_0LE1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_13 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0LD_1LC0LG_0RF1RE_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE0RD_1RC0RG_0LF1LE_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5307_14 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_0LC0LB_1RB0RF_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_0RC0RB_1LB0LF_1LC0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_15 : ~halts (TM_from_str "1RB---_1LC0LF_0LC1LD_1LE0LD_0RE1LF_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RC1RD_1RE0RD_0LE1RF_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5307_16 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_1RB1RE_1RD---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RB_1LB1LE_1LD---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5307_17 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LC_0RF1RE_1LG0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RC_0LF1LE_1RG0LF_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_18 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LD_0RD1RE_1LG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RD_0LD1LE_1RG0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_19 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1RD1RC_---1LF_1RG1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1LD1LC_---1RF_1LG1RG_1RD0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_20 : ~halts (TM_from_str "1RB---_1LC0LF_1LG0LD_1RE0RF_1RC1LB_1RE0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RG0RD_1LE0LF_1LC1RB_1LE0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_21 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1RD_1LG0LE_1LB0RC_1LD---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LE1LD_1RG0RE_1RB0LC_1RD---_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_22 : ~halts (TM_from_str "1RB---_1LC0LG_0LC1LD_1LE0LD_1RF---_0RF0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RC1RD_1RE0RD_1LF---_0LF0LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_23 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LB_0RE1RD_1LF1RE_1LC0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0RB_0LE1LD_1RF1LE_1RC0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5307_24 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_---1RE_0RF1RD_1RG0RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1RB_---1LE_0LF1LD_1LG0LB_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
