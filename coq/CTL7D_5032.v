(* CTL7D_5032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5032) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_00 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1RA_1LE0LD_0RF0LG_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD1LA_1RE0RD_0LF0RG_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD---_1LE0RA_1LF0LC_0LB0LE_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0LD---_1RE0LA_1RF0RC_0RB0RE_1LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_02 : ~halts (TM_from_str "1RB0RE_1RC1LE_0LD1LA_---1LC_1LF1RA_1LG0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_0RD1RA_---1RC_1RF1LA_1RG0RB_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD1RG_0LE0RF_1LF---_0LB1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD1LG_0RE0LF_1RF---_0RB1RB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_04 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RG_1RE1LC_0LD0RF_1LE1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LG_1LE1RC_0RD0LF_1RE1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_05 : ~halts (TM_from_str "1RB0RF_0LC0LG_---1LD_1RE1LE_1LG1RA_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_---1RD_1LE1RE_1RG1LA_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE0LF_1RA1RG_1RB1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE0RF_1LA1LG_1LB1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LE0RD_1LE0RG_1RA1LD_1LC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_0RE0LD_1RE0LG_1LA1RD_1RC1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_08 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1RC_1LE1LB_1RA0LD_0RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1LD1LC_1RE1RB_1LA0RD_0LG---_1RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_09 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RG1RD_1LE---_1LF0LF_1RA0LE_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LG1LD_1RE---_1RF0RF_1LA0RE_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5032_10 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LB_1RE0LE_0RG1RF_1LC0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RA1RB_1LE0RE_0LG1LF_1RC0LE_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5032_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE1LB_0LF1LD_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE1RB_0RF1RD_1RG0RC_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_0RD1RA_1LE1RD_1RF0LA_0LE1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_0LD1LA_1RE1LD_1LF0RA_0RE1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_1LE1LF_1LC0LD_1LD1RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD---_1RE1RF_1RC0RD_1RD1LA_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_1LE1LF_1LC0LD_1LD1RA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD---_1RE1RF_1RC0RD_1RD1LA_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_15 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LA_1LE0RA_1RE0LC_1LE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RA_1RE0LA_1LE0RC_1RE1LF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_16 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LD_1LE1LD_1RA1LC_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RD_1RE1RD_1LA1RC_1LA0LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_17 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RG_1LE1LC_0RF0LD_0RD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1LG_1RE1RC_0LF0RD_0LD1LA_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_18 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_1RG0RE_0RF---_0LC0RD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LD0RB_1LG0LE_0LF---_0RC0LD_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_19 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LC0LC_1RF1LA_0RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE1RD_1RC0RC_1LF1RA_0LG1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE0LE_1LB1RG_0RD0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_1RE0RE_1RB1LG_0LD0LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_21 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RF1LA_1RG1RE_0RF---_1LF0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LF1RA_1LG1LE_0LF---_1RF0RB_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_22 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LB_---0RF_0RG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RB_---0LF_0LG0RF_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_23 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_1RE0RC_1RA1RD_1RG---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LD0RB_1LE0LC_1LA1LD_1LG---_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5032_24 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LC_1LA1LD_1RA1RF_0LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RC_1RA1RD_1LA1LF_0RG1LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
