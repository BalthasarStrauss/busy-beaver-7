(* CTL7D_1510.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1510) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RB_1LE---_1RF1LC_1LG1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LB_1RE---_1LF1RC_1RG1LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1510_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LG_1LA0RA_0LF0LE_---1LC_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0RG_1RA0LA_0RF0RE_---1RC_1LC1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RG_1LE1RF_1RA1LA_1RE1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LG_1RE1LF_1LA1RA_1LE1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RC_1LE0RG_1LF0LA_0RB1RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LC_1RE0LG_1RF0RA_0LB1LC_---1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RD_1LA---_0RD1LA_1LE0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0LD_1RA---_0LD1RA_1RE0LG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0LA_1RE1LB_1LA0LF_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD0RA_1LE1RB_1RA0RF_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LD0LE_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RD0RE_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RF_1LE---_1LG1LA_0RG0RE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LF_1RE---_1RG1RA_0LG0LE_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD1RE_1RE1LD_1RF1LG_1LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0LD1LE_1LE1RD_1LF1RG_1RD1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RG_1LE---_1LF1LE_0LA0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LG_1RE---_1RF1RE_0RA0RC_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LE_1LC1RF_1LC0LC_---0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RE_1RC1LF_1RC0RC_---0LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RB0RD_1LA1RA_1LD0LF_1LE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LB0LD_1RA1LA_1RD0RF_1RE0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_12 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LD1RD_1LA1RF_1RA1LA_1RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1RD1LD_1RA1LF_1LA1RA_1LG1RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_13 : ~halts (TM_from_str "1RB0LE_1LC---_1RD0RD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD0LD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_14 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_15 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF1LD_1RE---_1LA0RF_0LG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF1RD_1LE---_1RA0LF_0RG1LE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RG1LD_1RE---_1LA0RF_0LG1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LG1RD_1LE---_1RA0LF_0RG1LE_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_18 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1LB_1RG0RE_0LB1RF_---1RC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1RB_1LG0LE_0RB1LF_---1LC_1LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RG1LD_1RE---_1LA0RF_0LG1RE_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LG1RD_1LE---_1RA0LF_0RG1LE_1RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_20 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LA_1LE1RA_---1LF_0LC1LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1RA_1RE1LA_---1RF_0RC1RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_21 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA1LD_0LC1LF_0RD1RA_1LG---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LA1RD_0RC1RF_0LD1LA_1RG---_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_22 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RG_1RD---_1LB0RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LG_1LD---_1RB0LD_1LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_23 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_1RA0LC_1RB1LA_0RE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_1LA0RC_1LB1RA_0LE0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1510_24 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE0LG_1RF---_0RA0LB_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE0RG_1LF---_0LA0RB_0RG0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
