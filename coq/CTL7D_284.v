(* CTL7D_284.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 284) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1RD_1RE0LB_1RF0RG_1RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RD1LD_1LE0RB_1LF0LG_1LA0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LF1LD_0LE0LG_0LC0RA_1RF0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RF1RD_0RE0RG_0RC0LA_1LF0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LF0RA_1RE1RC_1RC---_1LG0LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1RF0LA_1LE1LC_1LC---_1RG0RB_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_03 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RD1RC_1LE0RF_---1LA_0LC1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LD1LC_1RE0LF_---1RA_0RC1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_04 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_0LB1LG_1RA0RF_0RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LE0RD_0RB1RG_1LA0LF_0LG---_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE1LD_1LE0LC_1RA1RF_1RG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1LE1RD_1RE0RC_1LA1LF_1LG0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LA1LA_0LF0LE_0RF0RD_0RG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0RA1RA_0RF0RE_0LF0LD_0LG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RD0LD_1LE0RF_1LA0LG_1RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0LD0RD_1RE0LF_1RA0RG_1LD1LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LE1LD_1LA0LC_0RA1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RE1RD_1RA0RC_0LA1LF_0RC1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RD1RA_0LE1LD_1RF0LF_0RB0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LD1LA_0RE1RD_1LF0RF_0LB0RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LA_1RB1RF_0RG1RB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA0RA_1LB1LF_0LG1LB_0LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LB_1LF1RB_0LG0LF_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA1RB_1RF1LB_0RG0RF_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RD1LB_1RF0LE_1RD0LB_0RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0LD1RB_1LF0RE_1LD0RB_0LA1LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RC_0LF0LC_1LF---_1RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA1LC_0RF0RC_1RF---_1LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RC_0RF0LB_0RF0RF_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA1LC_0LF0RB_0LF0LF_1RB1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_15 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LF1LE_1RC1LA_1RD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RF1RE_1LC1RA_1LD1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RD0RA_1LA0LF_1RC1RG_1LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LD0LA_1RA0RF_1LC1LG_1RD0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RF0RA_1LA0LF_1RC1RG_1LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LF0LA_1RA0RF_1LC1LG_1RD0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_18 : ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_0LE0LG_0RF1LF_1RA1LB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_---1RD_0RE0RG_0LF1RF_1LA1RB_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_284_19 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LB_1LE---_1LA0LG_0LC1RC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA1RB_1RE---_1RA0RG_0RC1LC_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_284_20 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA1LB_1LE---_1LA0LG_0LF1RC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA1RB_1RE---_1RA0RG_0RF1LC_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LB_1LE0LB_1LA0LG_0RB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD0RB_1RE0RB_1RA0RG_0LB0LA_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD0LB_1LE0LG_1RF---_1LG1RF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD0RB_1RE0RG_1LF---_1RG1LF_0RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1RA_0LE1RE_1RC1LB_0RG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE1LA_0RE1LE_1LC1RB_0LG1RD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_284_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1RD_1RF0LE_1LA1RE_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1LD_1LF0RE_1RA1LE_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
