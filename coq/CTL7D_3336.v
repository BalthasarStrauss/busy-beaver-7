(* CTL7D_3336.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3336) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_00 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LC_1LE0RE_1RA1LF_1RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RC_1RE0LE_1LA1RF_1LD0RG_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_01 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0LG_1RA1LC_0LA0LC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0RG_1LA1RC_0RA0RC_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_02 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LD0RE_0RG1LB_1LF0RA_1LA---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RD0LE_0LG1RB_1RF0LA_1RA---_1LE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LG_0RE0LD_1LC1RF_0LB---_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RG_0LE0RD_1RC1LF_0RB---_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_04 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LA0RD_1LG1LE_1RC1LF_---0LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RA0LD_1RG1RE_1LC1RF_---0RD_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_05 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_0LF1LC_0RF0RD_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RC_0RF1RC_0LF0LD_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3336_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RD_1LA0LE_1LD1LF_0LE1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LD_1RA0RE_1RD1RF_0RE1RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RB_---1LE_1RE1LF_1LA0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LB_---1RE_1LE1RF_1RA0RG_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_08 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD---_1LE1RB_1LF1LE_1LG0LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD---_1RE1LB_1RF1RE_1RG0RF_0LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_09 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA---_0LF1LE_1LD0RB_0LG0RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RA---_0RF1RE_1RD0LB_0RG0LE_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_10 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LD0RA_1LG0LC_1LF0RB_0LB1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RD0LA_1RG0RC_1RF0LB_0RB1RF_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_11 : ~halts (TM_from_str "1RB1RE_0LB1RC_0LD1RG_1RA1LE_1LD0LF_1LE0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_0RD1LG_1LA1RE_1RD0RF_1RE0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_12 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1LB1RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1RB1LF_0LD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LG_0RF0RC_1LD1RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LA0RD_1RC1RG_0LF0LC_1RD1LE_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_14 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LD1LC_0RE0LB_0RF---_1RG1RD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0RD1RC_0LE0RB_0LF---_1LG1LD_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_15 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1LC_1LE1LE_1LF0RE_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1RC_1RE1RE_1RF0LE_1LA0RF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_16 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1RE0LC_1LC1RF_0LA0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1LE0RC_1RC1LF_0RA0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_17 : ~halts (TM_from_str "1RB1RE_0LC1LC_1LD0LD_1RA1LC_0RG1RF_0RA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_1RD0RD_1LA1RC_0LG1LF_0LA1RA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_18 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LC0LD_1RA1LD_1RF0RG_1LE1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RC0RD_1LA1RD_1LF0LG_1RE1LA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_19 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LA1RE_1LB0LA_1RF0RD_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RA1LE_1RB0RA_1LF0LD_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_20 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1LC_1LA1LC_1RD1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD1RC_1RA1RC_1LD1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_21 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1LA_1LE0RA_1LG0LF_1LA0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LC_1LD1RA_1RE0LA_1RG0RF_1RA0RC_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_22 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1RB_0LA0LF_1LD1LF_1RG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD1LB_0RA0RF_1RD1RF_1LG1RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_23 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0LC_1LA1LF_0RB0LC_---0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0RC_1RA1RF_0LB0RC_---0RG_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3336_24 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
