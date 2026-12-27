(* CTL7D_5845.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5845) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RE0LD_0RE1LG_0RF---_1RA0LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LE0RD_0LE1RG_0LF---_1LA0RF_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RF1LD_1LE1LA_0LF1RF_0LG0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LF1RD_1RE1RA_0RF1LF_0RG0LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE0LD_0RD0RB_1LF0LC_1LG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE0RD_0LD0LB_1RF0RC_1RG1LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5845_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RA_1LA1LC_0RF0RB_1LG1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LA_1RA1RC_0LF0LB_1RG1LG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_1LE0LG_1LF1RB_1LA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LE1RD_1RE0RG_1RF1LB_1RA0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_05 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_---0LE_1RA0LF_1LG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_---0RE_1LA0RF_1RG1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD1RG_1LE0RB_0RG1LF_0RA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD1LG_1RE0LB_0LG1RF_0LA0LC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5845_07 : ~halts (TM_from_str "1RB0LD_0RC0LC_0RD0LA_1LE0RG_0LF---_1LC1RC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0LD0RA_1RE0LG_0RF---_1RC1LC_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LD_1LE0LB_1LF0LG_1LG1RF_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---1RD_1RE0RB_1RF0RG_1RG1LF_0LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_09 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LD1RC_0RE0LA_1RF0RD_1LG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1RD1LC_0LE0RA_1LF0LD_1RG---_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RB0LC_---0RE_1LF1RE_1LG0LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0LB0RC_---0LE_1RF1LE_1RG0RA_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_11 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LC1LE_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RC1RE_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RB---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_0RF1RC_0LB---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_1LC1LE_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_1RC1RE_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RG1LD_1LE0LC_1RF0RE_---0RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LG1RD_1RE0RC_1LF0LE_---0LB_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_15 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LD1LC_0RE1LF_0RB1RB_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RD1RC_0LE1RF_0LB1LB_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_16 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RA0LD_1LA1LE_0RF0RA_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LA0RD_1RA1RE_0LF0LA_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_17 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0RG1LE_0LA0LF_0RB1LD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0LG1RE_0RA0RF_0LB1RD_0RA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_18 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD0RF_1LE1LD_1LA---_0RG0RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RD0LF_1RE1RD_1RA---_0LG0LA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_19 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_0RD1LB_1RB0RG_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_0LD1RB_1LB0LG_0RE1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA---_1LG1LE_1LF1LE_1LA1RF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA---_1RG1RE_1RF1RE_1RA1LF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RE_1LE1LD_0RF0LB_1RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LE_1RE1RD_0LF0RB_1LG0LA_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RA_1LE---_0RB1LF_0LG1LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LA_1RE---_0LB1RF_0RG1RE_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_23 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1RB_1LE0RB_1LF---_0LG1RB_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1LB_1RE0LB_1RF---_0RG1LB_1RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5845_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_1LE0RF_0RB1RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_1RE0LF_0LB1LG_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
