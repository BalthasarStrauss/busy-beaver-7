(* CTL7D_5959.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5959) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RE1LF_0LC1RA_0RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LE1RF_0RC1LA_0LA0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_01 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RF_1LB1RD_1LC0LB_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LF_1RB1LD_1RC0RB_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_02 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RE1RD_1LE0LE_0RG0LF_0LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_0LE1LD_1RE0RE_0LG0RF_0RE0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE0LD_0LB1LG_0LG0RF_0RD---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE0RD_0RB1RG_0RG0LF_0LD---_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_---0LE_1LF1LC_0RG0LD_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_---0RE_1RF1RC_0LG0RD_0RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_05 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RE_1LF1LC_1RC0RE_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LE_1RF1RC_1LC0LE_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_06 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD0RA_1LF0LC_1LC1RE_0RB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD0LA_1RF0RC_1RC1LE_0LB1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_07 : ~halts (TM_from_str "1RB1RD_0RC1LF_0RD---_1RE0RA_1LB0LG_1LG0LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_0LD---_1LE0LA_1RB0RG_1RG0RD_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5959_08 : ~halts (TM_from_str "1RB1RD_0RC1RG_0RD---_0RE0RE_1LF0LB_0LF1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_0LD---_0LE0LE_1RF0RB_0RF1RA_0LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_09 : ~halts (TM_from_str "1RB1RD_0RC1RG_1RD1RA_0LE0LF_0LD1LE_0RA0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_1LD1LA_0RE0RF_0RD1RE_0LA0LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_10 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE0RF_0RB0RD_1LG0RE_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE0LF_0LB0LD_1RG0LE_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_11 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_0RG0RF_0RE1LE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_0LG0LF_0LE1RE_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_12 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0RF_1LE0RD_0RG0RE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0LF_1RE0LD_0LG0LE_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_13 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE0RA_0RG0LF_1LD0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE0LA_0LG0RF_1RD0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RD0LB_0RE1LD_1RF0LD_1RA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LD0RB_0LE1RD_1LF0RD_1LA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_1RE0RB_1LD---_1LG0RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_1LE0LB_1RD---_1RG0LD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_16 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE0RE_---0LF_1RB1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE0LE_---0RF_1LB1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_17 : ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1RA0LF_1RA0LG_1RE1LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_---1RD_1LA0RF_1LA0RG_1LE1RC_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_18 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RB0LD_1RE---_1LF0RA_1LC0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LB0RD_1LE---_1RF0LA_1RC0RE_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_19 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD0RB_1LE1RD_0RA0LF_0LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_0RD0LB_1RE1LD_0LA0RF_0RE1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_20 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD0RE_1LD1RA_0RB0RF_1LG0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0RD0LE_1RD1LA_0LB0LF_1RG0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_21 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0RD_0LA1RF_0LF---_0RB0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0LD_0RA1LF_0RF---_0LB0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_22 : ~halts (TM_from_str "1RB1RE_0RC1RF_0LD1RA_0LE1LB_0RG1RF_1LD0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_0RD1LA_0RE1RB_0LG1LF_1RD0LF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_23 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RA_0RA0RB_0LF0LD_0LE1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1LA_0LA0LB_0RF0RD_0RE1RF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5959_24 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RD0RA_0RG1LF_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LD0LA_0LG1RF_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
