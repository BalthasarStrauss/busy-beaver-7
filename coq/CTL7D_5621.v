(* CTL7D_5621.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5621) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_00 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RA0RD_1LG1LE_0LF1LE_0RA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LA0LD_1RG1RE_0RF1RE_0LA1RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0RA_1RE0LB_1RG1LF_0LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0LA_1LE0RB_1LG1RF_0RD0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0RA1LD_1LF0RF_1LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0RD_0LA1RD_1RF0LF_1RG1LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RB1LD_0LC0LG_0RA0LF_1LA0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LB1RD_0RC0RG_0LA0RF_1RA0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_04 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RF_0RD1LE_1RF0LB_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD1LF_0LD1RE_1LF0RB_1LA1LC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_05 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD0RA_---1LE_0LA0LF_0LG0LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD0LA_---1RE_0RA0RF_0RG0RF_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_06 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0LF_---0LE_1LG1LA_0RA0LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0RF_---0RE_1RG1RA_0LA0RB_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_07 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RD1LB_1RB0RE_---1RF_0LA1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0LD1RB_1LB0LE_---1LF_0RA1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD1LC_0LF1LE_---0LD_0RG1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RD1RC_0RF1RE_---0RD_0LG1RF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_09 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_1LC0RE_1LD0RD_1LG0RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_1RC0LE_1RD0LD_1RG0LE_0RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LC0LF_1LF1RA_0RC0LG_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1RC0RF_1RF1LA_0LC0RG_0LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_11 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RC1LA_1LG0LB_1LB1RF_0RE1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LC1RA_1RG0RB_1RB1LF_0LE1LE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_12 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1LC_0LA1LF_1LD1RG_0LD0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1LD1RC_0RA1RF_1RD1LG_0RD0LA_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5621_13 : ~halts (TM_from_str "1RB1RE_0RC0RB_0RD0RA_1LE0LF_0LF---_1RC0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0LD0LA_1RE0RF_0RF---_1LC0RG_1RF0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE0RA_0RF0LC_---1RA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE0LA_0LF0RC_---1LA_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RG0LD_0RE1LD_1LF1RC_0LB---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LG0RD_0LE1RD_1RF1LC_0RB---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_16 : ~halts (TM_from_str "1RB1RE_1LC1LF_---1LD_0LE0LG_1RA0LF_0RA1LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_---1RD_0RE0RG_1LA0RF_0LA1RF_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_17 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LE1LD_0RA0LG_1RA0LB_0RA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RE1RD_0LA0RG_1LA0RB_0LA1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1RD_1LB0RD_1LD0LF_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1LD_1RB0LD_1RD0RF_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_19 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0RG0LE_1RG0LF_1RD1LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0LG0RE_1LG0RF_1LD1RD_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_20 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1LG_0RE0LC_1LA1RA_---1LC_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1RG_0LE0RC_1RA1LA_---1RC_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5621_21 : ~halts (TM_from_str "1RB1RF_0LC1LD_0LB1RD_1LE0RD_0RG1RA_1LC---_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_0RB1LD_1RE0LD_0LG1LA_1RC---_0RF0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_22 : ~halts (TM_from_str "1RB1RF_0LC1RA_---1LD_1LE0LD_0RA1LG_1RG1RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_---1RD_1RE0RD_0LA1RG_1LG1LB_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_23 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RG1LD_1LE1LB_1RA0LD_1RA0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_0LG1RD_1RE1RB_1LA0RD_1LA0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5621_24 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_0RE0LG_1RA0RC_1RE1LD_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_0LE0RG_1LA0LC_1LE1RD_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
