(* CTL7D_5685.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5685) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC1RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RD1LC_---0RE_0RA0LF_1LE1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LD1RC_---0LE_0LA0RF_1RE1RB_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1RD_1LB0RD_0LB1LF_1LA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1LD_1RB0LD_0RB1RF_1RA0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5685_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0RE0LD_1LA0RF_1RD---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0LE0RD_1RA0LF_1LD---_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD---_0RG1LE_1RA0LF_0RC0LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD---_0LG1RE_1LA0RF_0LC0RB_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RA_0LF0LE_0RB0LD_1RG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LA_0RF0RE_0LB0RD_1LG1RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LC0RD_---1LE_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RC0LD_---1RE_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_07 : ~halts (TM_from_str "1RB0RG_1RC1LA_0RD0RF_1LE---_0LE1RB_1LF0RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RA_0LD0LF_1RE---_0RE1LB_1RF0LA_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_08 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD1LG_1RE1LE_0RA0LC_1RA---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD1RG_1LE1RE_0LA0RC_1LA---_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_09 : ~halts (TM_from_str "1RB1LA_0LC1LG_---1LD_0RE1LB_0RF1RF_1LA1RE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RG_---1RD_0LE1RB_0LF1LF_1RA1LE_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_10 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LE0RD_1LB0RE_1RF0LA_1LA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1RE0LD_1RB0LE_1LF0RA_1RA1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG0LD_0LE0LC_0RF1LD_0RB1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG0RD_0RE0RC_0LF1RD_0LB1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_0LE0LG_0RF1LD_0RB1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_0RE0RG_0LF1RD_0LB1LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LE0LC_0RF1LD_0RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RE0RC_0LF1RD_0LB0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LE0LC_0RF1LD_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RE0RC_0LF1RD_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_15 : ~halts (TM_from_str "1RB1LB_0LB1RC_1RD0RF_0RE0LA_1RF---_1LC0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1LD0LF_0LE0RA_1LF---_1RC0LG_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_16 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE---_1LA0RA_1LC0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE---_1RA0LA_1RC0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_17 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RF1RD_1RE1RG_1LA0RA_0LF0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_1LF1LD_1LE1LG_1RA0LA_0RF0LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_18 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD0RD_0RE1LA_1LB1RE_0LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LD0LD_0LE1RA_1RB1LE_0RG0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_19 : ~halts (TM_from_str "1RB1LB_0RC0LB_0RD0RF_1LE1RD_0LA1LG_0RG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_0LD0LF_1RE1LD_0RA1RG_0LG---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_20 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE1LF_---0RF_0LG1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LC_1RE1RF_---0LF_0RG1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_21 : ~halts (TM_from_str "1RB1LB_0RC0RD_1RD---_1LE0RB_1LG1LF_0LF1RA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LD_1LD---_1RE0LB_1RG1RF_0RF1LA_1RD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_22 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD0RD_1LA1RD_0LF0LA_1RG1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD0LD_1RA1LD_0RF0RA_1LG1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_23 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LC0RD_---1RE_1LF0RE_1LG1LA_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RC0LD_---1LE_1RF0LE_1RG1RA_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5685_24 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0RC_1LE---_1LA0LC_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0LC_1RE---_1RA0RC_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
