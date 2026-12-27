(* CTL7D_3224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_00 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LA0RD_1LB1LA_1LF1RE_---0RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RA0LD_1RB1RA_1RF1LE_---0LC_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_0LB0LF_---0RB_1LB0LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_0RB0RF_---0LB_1RB0RC_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LA_0LB0RF_1LA1RE_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LE0RA_0RB0LF_1RA1LE_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_03 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0LE1LC_1LF1RB_0LA1LA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LC_0RE1RC_1RF1LB_0RA1RA_0RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_04 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RA_0LE0LB_1RE1RF_1RA---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB0LA_0RE0RB_1LE1LF_1LA---_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_05 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RA_0LF0LE_0LD1LE_0RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD1LA_0RF0RE_0RD1RE_0LA---_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3224_06 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1RA_---0LE_1LF0LB_1LG0LD_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1LA_---0RE_1RF0RB_1RG0RD_0LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RA_1LE1RD_1RD1LF_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LA_1RE1LD_1LD1RF_0RA0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_08 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB1RC_1RE---_1RF1RA_1LG0LB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB1LC_1LE---_1LF1LA_1RG0RB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3224_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LA_1LE0LC_1RF0LD_0RB0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RA_1RE0RC_1LF0RD_0LB0LE_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LE0LD_0LA0LC_1RC1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_1RE0RD_0RA0RC_1LC1LD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_11 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD1RA_---1LE_1LF0LB_1RB1LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD1LA_---1RE_1RF0RB_1LB1RG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_12 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0RE_1LE1RG_0LB0RD_1LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD0LE_1RE1LG_0RB0LD_1RG---_1LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_1LE0RG_0RF---_1RA1RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_1RE0LG_0LF---_1LA1LG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_14 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1LC1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1RC1LA_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_15 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA0RC_---0LB_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA0LC_---0RB_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_16 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LG1LD_0LE---_0RF1RE_1RA1LC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1RG1RD_0RE---_0LF1LE_1LA1RC_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_17 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0RG_1LD1LE_1RF0LE_1RA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD0LG_1RD1RE_1LF0RE_1LA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_18 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LD_1LB1RA_1LF1LE_1LG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LA_1RF1RE_1RG1RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LB_1RA0LF_1LG---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0RE0RB_1LA0RF_1RG---_0RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_21 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LG0LD_1RA0LE_1LD1LF_0RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0RG0RD_1LA0RE_1RD1RF_0LA0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_22 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LC1LG_0RA0RC_0RC1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RE0RD_1RC1RG_0LA0LC_0LC1RA_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_23 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1RA_0LB1LE_1RC1LC_0LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1LA_0RB1RE_1LC1RC_0RG0RA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3224_24 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD0LG_1RA0RE_0LE1LF_0LG---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LD_1RD0RG_1LA0LE_0RE1RF_0RG---_1RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
