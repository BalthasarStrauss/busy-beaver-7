(* CTL7D_3709.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3709_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE1LG_1LF0LC_1LC0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1RE1RG_1RF0RC_1RC0LA_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_0LC1LD_1RC1LF_1RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA0RD_0RC1RD_1LC1RF_1LG0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_04 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RE_1LB1LD_---1RF_1RC0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LE_1RB1RD_---1LF_1LC0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_05 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD---_1RE0LB_0LF0RA_1LG1RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD---_1LE0RB_0RF0LA_1RG1LF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_06 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RA_1LE0LD_1LB1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD1LA_1RE0RD_1RB1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RA_1RE---_1LF1LE_1LA0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LA_1LE---_1RF1RE_1RA0RG_0RE0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LG_1LE0LD_1LF0LE_1RB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RG_1RE0RD_1RF0RE_1LB1LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_09 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1LE_1RG0LC_1RA1LE_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1RE_1LG0RC_1LA1RE_0LG0LD_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_1LE1LF_1LF0LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD0RF_1RE1RF_1RF0RD_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_11 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LD_1RA1LE_0LF1LC_0RB0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RD0RD_1LA1RE_0RF1RC_0LB0RF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RG0LE_0LA1RF_0RD1RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LD1RC_1LG0RE_0RA1LF_0LD1LA_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_13 : ~halts (TM_from_str "1RB0RG_0LC0LB_---0RD_1LE0RG_1LF0LD_1RD0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_---0LD_1RE0LG_1RF0RD_1LD0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_14 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RC1LD_0LE1LF_1LC---_1RG1LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LC1RD_0RE1RF_1RC---_1LG1RB_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_15 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD1LC_1RE0LF_---1RF_0LB0RB_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD1RC_1LE0RF_---1LF_0RB0LB_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_16 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LC0LD_0RE0LE_1LF---_1LA0LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RC0RD_0LE0RE_1RF---_1RA0RA_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_17 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1LC_0LE0LA_1RA1LC_---1RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1RC_0RE0RA_1LA1RC_---1LD_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_18 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD1RA_0RE---_1LF1RF_0LA0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD1LA_0LE---_1RF1LF_0RA0RG_1RE0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_19 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LE0LE_1RB0LD_1LA0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RE0RE_1LB0RD_1RA0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_20 : ~halts (TM_from_str "1RB0RG_1LC---_0RE1LD_1LC1RE_0LF0LE_1RF0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LE1RD_1RC1LE_0RF0RE_1LF0LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_21 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_0RE0LF_0LC1RC_1LD0LD_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_0LE0RF_0RC1LC_1RD0RD_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3709_22 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RE0RD_1RF1LE_1LB1RC_---0RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LE0LD_1LF1RE_1RB1LC_---0LA_1RC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_23 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0LB_1RF1LE_1RE0RC_1LB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0RB_1LF1RE_1LE0LC_1RB0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3709_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA0LD_1LE1RF_1LF1RC_1LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA0RD_1RE1LF_1RF1LC_1RG---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
