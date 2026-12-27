(* CTL7D_3761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RD1LD_0LE0LC_0RF1LF_1RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LD1RD_0RE0RC_0LF1RF_1LG1RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_0LF0LA_1RE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_0RF0RA_1LE1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1LA0LB_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1RA0RB_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_04 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RB0LD_1LE0LC_0RF1RA_1LD1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LB0RD_1RE0RC_0LF1LA_1RD1LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_05 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1LA0RF_1LG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1RA0LF_1RG1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RG_1RA0LE_1RD1LF_1LD1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LG_1LA0RE_1LD1RF_1RD1RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_07 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RA_1RE---_0RF1LE_0LG0LF_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LA_1LE---_0LF1RE_0RG0RF_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_08 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_1RE1RF_1LC1LE_---0RA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_1LE1LF_1RC1RE_---0LA_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_09 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD1LD_1LE1LC_0RF0RD_---1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_0RD1RD_1RE1RC_0LF0LD_---1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3761_10 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD1LD_0LE0LC_1LA1LF_1RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD1RD_0RE0RC_1RA1RF_1LG1RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_11 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD0RF_1RA1LB_1LF1LD_0RD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1RD0LF_1LA1RB_1RF1RD_0LD0RG_0RE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3761_12 : ~halts (TM_from_str "1RB1RA_1RC1RB_0RD1RE_0LE0RA_1LF1RG_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_0LD1LE_0RE0LA_1RF1LG_1LA0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_13 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RB_0LE1LE_1LF0LD_0LG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1LB_0RE1RE_1RF0RD_0RG0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_14 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RE1LD_1LC0LF_---1RA_1RG1LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LG_1LE1RD_1RC0RF_---1LA_1LG1RG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_15 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RB1LD_1LC0LA_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LE_1LB1RD_1RC0RA_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_16 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_0LF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_0RF0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_17 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_0RF0LB_1RF0RG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_0LF0RB_1LF0LG_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_18 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_0RG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_0LG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_19 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_1RE0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_1LE0LG_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_20 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RA1LD_1LE1RD_1RC1LF_1RA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LA1RD_1RE1LD_1LC1RF_1LA0RE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_21 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LB_---1LE_1LF1LE_0RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RB_---1RE_1RF1RE_0LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_22 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1RG_1LE1RB_1LF0LE_1LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD1LG_1RE1LB_1RF0RE_1RA1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3761_23 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3761_24 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RE_0RB0LE_1LC0LE_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LE_0LB0RE_1RC0RE_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
