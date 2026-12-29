(* CTL7D_6899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RF_0LE---_1LA0LC_1RG0LA_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD0LF_0RE---_1RA0RC_1LG0RA_1LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1LE0RA_1LA0LC_1LC1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1RE0LA_1RA0RC_1RC1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RE_1RE0LG_1LA0RD_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LE_1LE0RG_1RA0LD_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6899_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_0LC1RE_0RF1RG_1RD0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_0RC1LE_0LF1LG_1LD0RC_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_04 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1LE1RF_0RE1RD_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1RE1LF_0LE1LD_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_05 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1LD_1LC1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1RD_1RC1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_06 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1LE_1RF0LD_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1RE_1LF0RD_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1RE_1LD1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1LE_1RD1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_08 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG1RD_0RE1RB_1RF1RB_1LA1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG1LD_0LE1LB_1LF1LB_1RA1RF_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LC_1LA0RB_1LD1RD_---0LG_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RD0RC_1RA0LB_1RD1LD_---0RG_0RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_10 : ~halts (TM_from_str "1RB0LF_0LC1RF_---1RD_1LE1RG_1LF1RE_0RD1LA_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_---1LD_1RE1LG_1RF1LE_0LD1RA_1RG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_11 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LD1LC_0RE0RB_1RB0RG_1RA0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_0RD1RC_0LE0LB_1LB0LG_1LA0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_12 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LE1LD_1LC---_1RE0RA_1LF1LB_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RE1RD_1RC---_1LE0LA_1RF1RB_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LE1LD_1LC0RA_1RD---_1LF1LB_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RE1RD_1RC0LA_1LD---_1RF1RB_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LE_1LE0RG_1RG1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RE_1RE0LG_1LG1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_15 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1LE1LG_1RC0RF_1LF1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD0LA_1RE1RG_1LC0LF_1RF1RC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_0RE---_1RC0LC_0LG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_0LE---_1LC0RC_0RG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_17 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_18 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0RG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0LG_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_19 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RC0RD_1LE0LG_0LE1LA_1LG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LC0LD_1RE0RG_0RE1RA_1RG0RF_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_20 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RF0LD_1RE1LA_0RE1RC_0LA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LF0RD_1LE1RA_0LE1LC_0RA0LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_21 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RC1RD_0RF1LB_1RC1LA_0LA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LC1LD_0LF1RB_1LC1RA_0RA0LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_22 : ~halts (TM_from_str "1RB0LF_1LC0LF_---1LD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_---1RD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_23 : ~halts (TM_from_str "1RB0LF_1LC0LF_---1RD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_---1LD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6899_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE0LG_0LE1RA_---1RD_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA1RD_1LE0RG_0RE1LA_---1LD_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
