(* CTL7D_6301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0LG_0LA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0RG_0RA0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RA1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_1LE1RC_1LF1RD_---1LG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_1RE1LC_1RF1LD_---1RG_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LB_1RE1LG_1LF0LF_0RB1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD0RB_1LE1RG_1RF0RF_0LB1RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RA0LD_1LC0LG_---0RC_1RC1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LA0RD_1RC0RG_---0LC_1LC1LF_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LA_0LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RA_0RD0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6301_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_---0LD_0RE1LB_1LF1LD_0RG0LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_---0RD_0LE1RB_1RF1RD_0LG0RA_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE0RC_0LB1LF_1RC1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LC_1RE0LC_0RB1RF_1LC1RG_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RG1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LG1RG_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_09 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA---_0RE0RD_1RC0LG_0LF1RA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA---_0LE0LD_1LC0RG_0RF1LA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_10 : ~halts (TM_from_str "1RB0LF_1LC0LD_---1LD_1RE1LE_0RA0LB_1RG0RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_---1RD_1LE1RE_0LA0RB_1LG0LG_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LE0LA_0LA0RG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE1RD_---0RB_0LG1LA_1RB0LE_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE1LD_---0LB_0RG1RA_1LB0RE_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_13 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RF_1LB0RC_1LA0RC_1LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LF_1RB0LC_1RA0LC_1RB1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_14 : ~halts (TM_from_str "1RB0LG_0LC1RE_---1LD_1LE1LD_1RF1RA_1LG0RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_---1RD_1RE1RD_1LF1LA_1RG0LB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_15 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0RB_1LE---_0LE1RF_1RB0LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0LB_1RE---_0RE1LF_1LB0RC_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_16 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0LF_1RE0RG_1RF---_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0RF_1LE0LG_1LF---_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_0LE---_0RB1LA_1RG0LA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_0RE---_0LB1RA_1LG0RA_1RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_19 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_0RA0LE_0RD0LD_0LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LF_0LA0RE_0LD0RD_0RG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_20 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE0RG_1LA0LA_1LC0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE0LG_1RA0RA_1RC0RD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_21 : ~halts (TM_from_str "1RB0RA_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_22 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_23 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LA0LD_1LE1RC_1LF---_0LC0LE_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RA0RD_1RE1LC_1RF---_0RC0RE_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6301_24 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LA0LD_1LE1RC_1LF---_0LC0RB_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RA0RD_1RE1LC_1RF---_0RC0LB_0RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
