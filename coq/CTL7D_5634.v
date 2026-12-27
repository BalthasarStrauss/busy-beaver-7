(* CTL7D_5634.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5634) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LB1LD_0RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RB1RD_0LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5634_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RG0LD_0LE1LC_1RF0LE_1RG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LG0RD_0RE1RC_1LF0RE_1LG---_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LE0LD_0RA---_0LC0LF_0LG0RA_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RE0RD_0LA---_0RC0RF_0RG0LA_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LE1LD_0RA0LG_0LC1LF_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RE1RD_0LA0RG_0RC1RF_1LF0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_04 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RD0LC_1RE1RD_1RA0RF_1LC0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_0LD0RC_1LE1LD_1LA0LF_1RC0LG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RG_1LA1RF_0RF1LE_---1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LG_1RA1LF_0LF1RE_---1LG_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_06 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_0RC1RD_1LF0LC_1RD1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_0LC1LD_1RF0RC_1LD1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1LF_1LE0LA_---1LA_0RG1RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1RF_1RE0RA_---1RA_0LG1LG_1LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_08 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RF_1RE---_1LA1RC_1RD0LG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD1LF_1LE---_1RA1LC_1LD0RG_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_09 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RA_1LB1LC_1RG1RF_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD1LA_1RB1RC_1LG1LF_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_---0RD_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_11 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LA0LC_1LF0RE_1LC0RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RA0RC_1RF0LE_1RC0LF_1LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_0RA1RD_1RB0LF_1LG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA1RE_0LA1LD_1LB0RF_1RG1RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_13 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD---_1RD1RE_1LF0RE_1LG1LD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD---_1LD1LE_1RF0LE_1RG1RD_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5634_14 : ~halts (TM_from_str "1RB1LC_0LC---_0RG1LD_1LE0LA_0RF1LG_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0LG1RD_1RE0RA_0LF1RG_1LG1LF_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_15 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LC0LD_1LE1LD_0RF1RG_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RC0RD_1RE1RD_0LF1LG_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_16 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LD_1LE1LD_0RG1RF_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RD_1RE1RD_0LG1LF_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5634_17 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1LA_1LE---_0LG1LF_0RB0LF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1RA_1RE---_0RG1RF_0LB0RF_0RA0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_18 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LE_0RB1RA_1LF---_0LG0LC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RE_0LB1LA_1RF---_0RG0RC_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_19 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB0LA_1RF0LE_1RA1RG_---0RE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB0RA_1LF0RE_1LA1LG_---0LE_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RD---_1LG0LA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LD---_1RG0RA_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_21 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RD---_1LG0LA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LD---_1RG0RA_0RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_22 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LE_1LE1RF_1LF0LA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD1RE_1RE1LF_1RF0RA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_23 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE0RA_0LG1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB1RA_0LE0LA_0RG1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5634_24 : ~halts (TM_from_str "1RB1LC_1LC1LG_1LD0LD_0RE0LC_1LF0RA_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1RD0RD_0LE0RC_1RF0LA_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
