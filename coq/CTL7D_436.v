(* CTL7D_436.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 436) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LE0LD_1LA1RE_1RA0LF_1LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0RE0RD_1RA1LE_1LA0RF_1RE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE0RE_0LF0LB_1LA---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE0LE_0RF0RB_1RA---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0RA1LE_0RF0LF_1RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0LA1RE_0LF0RF_1LA1RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1LE0LF_1LA1RA_1LD1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LE0RD_1RE0RF_1RA1LA_1RD1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_04 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LF1LD_1RE1LC_0RA1RF_0RG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_0RF1RD_1LE1RC_0LA1LF_0LG0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RB0RE_1RF---_1RG1RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LB0LE_1LF---_1LG1LC_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LA_1RA0LE_1LD1LG_---1RA_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RA_1LA0RE_1RD1RG_---1LA_0RE1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LD_1LA1LD_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RD_1RA1RD_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RG1LD_1LA1LF_1RA1RB_1RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LG1RD_1RA1RF_1LA1LB_1LE1RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LC1RG_1RB0RF_---1RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RC1LG_1LB0LF_---1LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_0LC1LG_1LA1RE_0RE0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_0RC1RG_1RA1LE_0LE0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_1LE0LE_0LF0LD_0RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA0RD_1RE0RE_0RF0RD_0LA1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0RD_0LG0RB_1LA0LD_0LB0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0LD_0RG0LB_1RA0RD_0RB0LA_0LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC0RC_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC0LC_0LG0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_14 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE0RD_0RA1RC_0LA0LF_1LA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE0LD_0LA1LC_0RA0RF_1RA---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_436_15 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_1LE0LA_0RF0RA_1LE1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_1RE0RA_0LF0LA_1RE1LA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_16 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0LE1RE_0RG0RF_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0RE1LE_0LG0LF_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_17 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0RG1RE_---0RF_0LC0RB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0LG1LE_---0LF_0RC0LB_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_436_18 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RE1LA_1LB1RE_1LC1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LE1RA_1RB1LE_1RC1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_19 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RE0LD_1LB1LA_1RF0RF_1RA1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LE0RD_1RB1RA_1LF0LF_1LA1LC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_20 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF1LD_1LA0LE_---1RD_1RG1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RF1RD_1RA0RE_---1LD_1LG1RF_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB0RE_1RF1LG_0LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB0LE_1LF1RG_0RC0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_436_22 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB1RE_0RF0LB_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB1LE_0LF0RB_0LG1LB_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA0LD_1LA1LD_1RA0RF_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA0RD_1RA1RD_1LA0LF_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_436_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA0LG_0RF---_1RB1RA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LF0RD_1RA0RG_0LF---_1LB1LA_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
