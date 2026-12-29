(* CTL7D_6931.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6931) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_0LB0RE_1RF---_1RA1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA0RD_0RB0LE_1LF---_1LA1LG_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_01 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RA1LD_1RD1RF_0RE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LA1RD_1LD1LF_0LE0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_02 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD1LB_0RA1RD_0LA0RF_---1RG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD1RB_0LA1LD_0RA0LF_---1LG_0LG0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LB_1RA1RA_0LC0RF_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RB_1LA1LA_0RC0LF_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1LC0LD_0LF0RF_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_1RC0RD_0RF0LF_0LA0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LC1LD_1RA1RB_0LD1LD_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RC1RD_1LA1LB_0RD1RD_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_1LC1RB_1LF1RE_---0LG_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_1RC1LB_1RF1LE_---0RG_1LG1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1RC0LB_1RF1LG_0RC1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA0RD_1LC0RB_1LF1RG_0LC1LE_---1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_08 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_---0LF_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_---0RF_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE0LD_1RA1LD_0LD1RF_1LG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE0RD_1LA1RD_0RD1LF_1RG0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RG_1LE1LE_1RA0LF_0LE0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB0LG_1RE1RE_1LA0RF_0RE0RC_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RB_1LE0LC_0RF0LG_1LG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LB_1RE0RC_0LF0RG_1RG1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RG_1LA0RA_---1LD_0RA0LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LG_1RA0LA_---1RD_0LA0RF_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1RA0LE_0RG1LF_1RG1LE_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_1LA0RE_0LG1RF_1LG1RE_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_14 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LC0LD_1RA1RE_0RF1LG_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RC0RD_1LA1LE_0LF1RG_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_15 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RB1RA_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LB1LA_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_16 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA0RD_1RE0LG_1LF1RD_1LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LA0LD_1LE0RG_1RF1LD_1RB0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_17 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RD_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LD_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6931_18 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LD1LC_1LE0RG_1LF---_1RG1RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_0RD1RC_1RE0LG_1RF---_1LG1LF_1RB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_19 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_20 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD1RD_1RC0LE_1LA0LD_0RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RD1LD_1LC0RE_1RA0RD_0LB1LG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_21 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD---_1LE0LG_1RF0LD_1RA0RE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD---_1RE0RG_1LF0RD_1LA0LE_0LC1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6931_22 : ~halts (TM_from_str "1RB0RF_1LB0RC_---1RD_0RE0RA_1RF1RD_1LG0LF_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_---1LD_0LE0LA_1LF1LD_1RG0RF_1LC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_23 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_0LC0LE_---1RC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_0RC0RE_---1LC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6931_24 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1RA_1RB0LE_0LG1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1LA_1LB0RE_0RG1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
