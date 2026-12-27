(* CTL7D_3573.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3573) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG0LD_1RA0LC_0RF1RG_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG0RD_1LA0RC_0LF1LG_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE1RB_1LA1LE_1RG1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RC_1RE1LB_1RA1RE_1LG1LD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA1LF_0LD0LA_0RA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA1RF_0RD0RA_0LA0LG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1LB_0RE---_1LF0LG_1LA1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD1RB_0LE---_1RF0RG_1RA1RF_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RA0LE_0LF---_1RD0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LA0RE_0RF---_1LD0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_1RA1LD_---0LF_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_1LA1RD_---0RF_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3573_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE1LD_0LC1LB_1RF1RA_---0RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE1RD_0RC1RB_1LF1LA_---0LE_1RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_07 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LG1RD_0RB1LA_1RD0LD_0RC---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RG1LD_0LB1RA_1LD0RD_0LC---_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_08 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD0LB_0RG0RE_1RF1LE_---1RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LD0RB_0LG0LE_1LF1RE_---1LG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3573_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0RB_1LA1RB_1LD1LF_0LA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---0LB_1RA1LB_1RD1RF_0RA1RG_0RB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3573_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LF1RD_---0RE_0RB0LD_0LA0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0RF1LD_---0LE_0LB0RD_0RA0RG_1RG1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_1RA1LB_---1LC_0LD0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA1RD_1LA1RB_---1RC_0RD0LG_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3573_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RB1LD_1LE0LF_1RC1LB_0RG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LB1RD_1RE0RF_1LC1RB_0LG---_0LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_13 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1LF1LE_0RG0LF_1RG1LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1RF1RE_0LG0RF_1LG1RC_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_14 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RG_0LF0LE_---0RD_1LB0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LG_0RF0RE_---0LD_1RB0LC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_15 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_1RB0LA_1LC1LD_---1LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_1LB0RA_1RC1RD_---1RB_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_16 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RG_1LA0LA_1RF0LA_1RB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD0LG_1RA0RA_1LF0RA_1LB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LG_1LE1RA_1LA1LF_0LC---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RG_1RE1LA_1RA1RF_0RC---_0RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RG_0LD1LE_1LA0LF_1RD0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LG_0RD1RE_1RA0RF_1LD0LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RC_1LE1LF_1LA0LD_1LG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LC_1RE1RF_1RA0RD_1RG0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA0LG_0LA0LF_1RF1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA0RG_0RA0RF_1LF1RE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RE_0LA0LF_1RF1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA0LE_0RA0RF_1LF1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_22 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA0LD_0RF0LG_0LC1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_1RA0RD_0LF0RG_0RC1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3573_23 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RF_1LG0LA_1LF1LC_1RB1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0LF_1RG0RA_1RF1RC_1LB1LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3573_24 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LA_1LA1RF_1LD0RE_---0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0RA_1RA1LF_1RD0LE_---0LG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
