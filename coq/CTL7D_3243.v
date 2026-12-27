(* CTL7D_3243.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3243) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_00 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LG0LE_1LA1RC_0LE0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RG0RE_1RA1LC_0RE0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3243_01 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RF_1RE0RE_1LA0RG_0LA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LF_1LE0LE_1RA0LG_0RA0RF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1LF_1LA1LD_0RG0RA_1RB0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1RF_1RA1RD_0LG0LA_1LB0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_03 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RE_1LA0LC_1RB1LC_1LC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LE_1RA0RC_1LB1RC_1RC0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_04 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE0LG_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE0RG_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_05 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RD_1RE1RG_1LF0RA_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1LD_1LE1LG_1RF0LA_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_06 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RF_0RE1LA_0LF---_1LA0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LF_0LE1RA_0RF---_1RA0RD_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_07 : ~halts (TM_from_str "1RB1LG_0LC0LB_0RE1LD_0RE0LA_1RE1LF_1RA0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_0LE1RD_0LE0RA_1LE1RF_1LA0LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_08 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RD0LD_1LE1RE_0LF0RC_1LA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_0LD0RD_1RE1LE_0RF0LC_1RA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_09 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RA0RD_1LE1RB_1LF1LB_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0LA0LD_1RE1LB_1RF1RB_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_10 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0LA_1RE1LD_0RF1RE_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD0RA_1LE1RD_0LF1LE_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_11 : ~halts (TM_from_str "1RB1LG_0RC0LG_1LD0RA_1RE1LA_---1RF_1RC0RB_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_1RD0LA_1LE1RA_---1LF_1LC0LB_0LD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_12 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD1RF_1LE0LA_0LA0LD_1RB---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD1LF_1RE0RA_0RA0RD_1LB---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_0LE0LC_1LF0LE_1RC1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_0RE0RC_1RF0RE_1LC1RA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_14 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_1LA1LA_0RF1RB_1RD0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_1RA1RA_0LF1LB_1LD0LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_15 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RB_1LE---_1LF1RE_0LB1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LB_1RE---_1RF1LE_0RB1RA_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_16 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LD_0LD0LE_1LA1RC_0RB1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RD_0RD0RE_1RA1LC_0LB1LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_17 : ~halts (TM_from_str "1RB1LG_0RC1RG_0RD1RE_0RE---_1LF0LF_1LA0LE_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_0LD1LE_0LE---_1RF0RF_1RA0RE_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_18 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RG1RD_---0RE_1RF0LC_0RB0RC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LG1LD_---0LE_1LF0RC_0LB0LC_0RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_19 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LC_1RA0LA_---0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RC_1LA0RA_---0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_20 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1RE0LD_1RE0RF_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_1LE0RD_1LE0LF_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_21 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LG1LD_1LE0LF_1LF0LD_0RB1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RG1RD_1RE0RF_1RF0RD_0LB1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD0LC_0RE---_0LC1RF_1LA1RF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD0RC_0LE---_0RC1LF_1RA1LF_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_23 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---1RF_1LA1RB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---1LF_1RA1LB_0RB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3243_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_0LE1LB_1LA1RF_0RG0RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_0RE1RB_1RA1LF_0LG0LE_0RA1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
