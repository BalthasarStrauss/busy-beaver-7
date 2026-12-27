(* CTL7D_2878.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2878) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_1LA1LE_1LG1LF_0RG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_1RA1RE_1RG1RF_0LG0RD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE1RB_1RA1LF_1RC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE1LB_1LA1RF_1LC0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LB0LF_1RA0RD_0LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RB0RF_1LA0LD_0RG1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA1LD_1RE1LC_---1RF_0RA0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA1RD_1LE1RC_---1LF_0LA0LG_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LD_1RE0LC_1RB0RD_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RD_1LE0RC_1LB0LD_1LA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1LB0LA_0RA0RG_---1RB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1RB0RA_0LA0LG_---1LB_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_---1LD_1LE0RF_1LF0LD_1RA0RC_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---1RD_1RE0LF_1RF0RD_1LA0LC_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_08 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD1LA_0RF0RA_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD1RA_0LF0LA_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_09 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RE1LD_0LC1LG_1RA0LF_1RD1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LE1RD_0RC1RG_1LA0RF_1LD1RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_10 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LD_---0RF_1RG1RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RD_---0LF_1LG1LF_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_11 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RD1LB_1RA1LD_0RG0LF_---0RD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1LD1RB_1LA1RD_0LG0RF_---0LD_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LC_1LE1LB_0LF0RA_1RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RC_1RE1RB_0RF0LA_1LG0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2878_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LA1RB_1RB0RB_1LG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF0RD_1RA1LB_1LB0LB_1RG0RE_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_14 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RE1LD_1LC0LC_0RG1RF_---0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LE1RD_1RC0RC_0LG1LF_---0LB_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_---0LD_1RE1LD_1RA1RF_0RB0LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_---0RD_1LE1RD_1LA1LF_0LB0RG_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_16 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LB1RG_---1LB_0RG0LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RB1LG_---1RB_0LG0RF_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_17 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RG_1RE1LF_1RF0RA_1LD0LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LG_1LE1RF_1LF0LA_1RD0RG_0RF0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_18 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RE_0LC1LB_0RA0RF_0LA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1RD0LE_0RC1RB_0LA0LF_0RA0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_19 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LD_1RB0LE_0RF1LB_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB1RD_1LB0RE_0LF1RB_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2878_20 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1LB_1LE1RG_1LF0LF_---0LA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD1RB_1RE1LG_1RF0RF_---0RA_0LA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2878_21 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RF_1LD0RA_1LB0LE_0RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0LF_1RD0LA_1RB0RE_0LC0LG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2878_22 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0RA_1LA0LA_0RG0LF_1LC1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_0LD0LA_1RA0RA_0LG0RF_1RC1RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_23 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0LE_0RF0LG_1LB1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0RE_0LF0RG_1RB1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2878_24 : ~halts (TM_from_str "1RB1RF_0LC1LC_1RD0LB_1RE0LG_1RF1RC_1RA0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RC_1LD0RB_1LE0RG_1LF1LC_1LA0LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
