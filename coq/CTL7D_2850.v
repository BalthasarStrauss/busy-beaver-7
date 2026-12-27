(* CTL7D_2850.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2850) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_1RB0LB_1RE1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_1LB0RB_1LE1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_1RE0LA_1RB1LF_0LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LF_1LE0RA_1LB1RF_0RF0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1RF0LE_1LB0LF_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1LF0RE_1RB0RF_1RG1RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1RF0LE_1LB0LG_1LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1LF0RE_1RB0RG_1RG0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_04 : ~halts (TM_from_str "1RB0LD_1RC1LC_1RD0RA_1LE0RF_1RG1LF_0RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1LD0LA_1RE0LF_1LG1RF_0LG1RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2850_05 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1RB1LE_1LB1LG_0LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_1RA0LF_1LB1RE_1RB1RG_0RG0LA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_06 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RC_1LE0RB_0LF---_1LA0LC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD0LC_1RE0LB_0RF---_1RA0RC_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RF_0LE0LE_1RA1LA_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0LF_0RE0RE_1LA1RA_0RA1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RF_0LE1LD_1LF1LG_1LA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0RA0LF_0RE1RD_1RF1RG_1RA1LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RF_1LG0RE_1LF1RD_1RC0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0RA0LF_1RG0LE_1RF1LD_1LC0RE_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RD_1LA1LE_1RD0RA_0RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA1LD_1RA1RE_1LD0LA_0LE0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2850_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LG1LE_0LF1LA_1LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RG1RE_0RF1RA_1RB1LA_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LE_1LB1LD_1RA0LC_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1RE_1RB1RD_1LA0RC_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RB_1RG0LE_0LC0LD_1RF0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LB_1LG0RE_0RC0RD_1LF0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0LF_1LA0LE_1LD1LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0RF_1RA0RE_1RD1RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0LG_0RE1LA_0LF0LC_1RA---_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0RG_0LE1RA_0RF0RC_1LA---_0LE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_16 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_17 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1LA_1RE0LB_1RF1LA_1LC0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_---1RA_1LE0RB_1LF1RA_1RC0LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_18 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LC_1RG1RE_1RF1LF_1RA0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA1RC_1LG1LE_1LF1RF_1LA0LC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_19 : ~halts (TM_from_str "1RB0LE_0LC1LD_---0RD_1LE1RF_1LA1LF_1RC0RG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_---0LD_1RE1LF_1RA1RF_1LC0LG_1LB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_20 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RD1LC_0RF1LA_0RB0LD_1LE1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1LD1RC_0LF1RA_0LB0RD_1RE1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_21 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LD1LC_1LE0RE_1RB1LA_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RD1RC_1RE0LE_1LB1RA_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_22 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE1LD_0LC0RE_0RB1LC_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RE1RD_0RC0LE_0LB1RC_0LG1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD1RG_0LE1LB_1LA1LF_1LD---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD1LG_0RE1RB_1RA1RF_1RD---_0RA1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2850_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_1LE---_0LG0RF_0RE1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LG_1RE---_0RG0LF_0LE1RD_1RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
