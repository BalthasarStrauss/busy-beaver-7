(* CTL7D_6470.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6470) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_0RD0RE_1LF1LG_0LA1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LF_0LD0LE_1RF1RG_0RA1LG_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1RG0LA_0RF1LF_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1LG0RA_0LF1RF_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_0RF1RE_1RD0LB_1LG---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_0LF1LE_1LD0RB_1RG---_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LA_1RB0RE_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA1RA_1LB0LE_0RC1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_0LE0RE_1LA0RB_0LF1RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD---_0RE0LE_1RA0LB_0RF1LA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_05 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LB1LA_---1RE_0RE1RF_1LC0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1RB1RA_---1LE_0LE1LF_1RC0LF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_06 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LB0RD_1LC0LE_1LF1RE_1LA0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RB0LD_1RC0RE_1RF1LE_1RA0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_07 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RC0LE_0RD0LD_1RB---_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LF_0LC0RE_0LD0RD_1LB---_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RD_0RE0LD_0LC0RF_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LD_0LE0RD_0RC0LF_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_09 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0RD_1LE1RD_0LB1LF_0LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0LD_1RE1LD_0RB1RF_0RA0RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE1LG_1LA1LF_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE1RG_1RA1RF_0RC0RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0LE_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0RE_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_---0LF_1LG0LC_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_1RA1RE_---0RF_1RG0RC_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LE1LF_1LA0RG_---0LG_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RE1RF_1RA0LG_---0RG_0RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_14 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RG_1LF---_0LC0LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LG_1RF---_0RC0RE_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_15 : ~halts (TM_from_str "1RB0RB_0RC---_0RD1RE_0RE1LG_1LF0LA_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_0LD1LE_0LE1RG_1RF0RA_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_16 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD1RC_1LE0LB_1LF---_1LB1RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_0LD1LC_1RE0RB_1RF---_1RB1LA_1RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_17 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1RA0LC_0RC1RB_0LG1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1LA0RC_0LC1LB_0RG1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_18 : ~halts (TM_from_str "1RB0RC_1LC---_1LD1RA_0LE0LG_1LG0RF_1RE1RD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RD1LA_0RE0RG_1RG0LF_1LE1LD_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_19 : ~halts (TM_from_str "1RB0RC_1RC0RD_1LC0RB_0RE0RA_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1RC0LB_0LE0LA_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6470_20 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RA1RE_1LA1RF_0RG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LA1LE_1RA1LF_0LG0RB_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_21 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0LE0RG_0RF0RE_0RB0LG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0RE0LG_0LF0LE_0LB0RG_1RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_22 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LC0RA_0RE0LB_1RF0LC_1LB---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RC0LA_0LE0RB_1LF0RC_1RB---_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_23 : ~halts (TM_from_str "1RB0RE_0RC0LG_0RD1RC_1LE0RC_1LF---_1LB0LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_0LD1LC_1RE0LC_1RF---_1RB0RA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6470_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0RD_0LE1LD_1LF1LG_1RA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0LD_0RE1RD_1RF1RG_1LA1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
