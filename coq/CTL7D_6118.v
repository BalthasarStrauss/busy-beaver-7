(* CTL7D_6118.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6118) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_00 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RF_1RE1LD_1RC0LD_1RB0RA_1LF0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_---0LD_1LA1LB_1RF0RE_1LC0LB_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_---0RD_1RA1RB_1LF0LE_1RC0RB_0LE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_02 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1RC_1RE0LF_1LF1LB_1LE0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1LC_1LE0RF_1RF1RB_1RE0LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RG_1RE1RG_1LF---_1LB1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LG_1LE1LG_1RF---_1RB1RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_04 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1LF_1RE0RA_1LF0RB_0RE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1RF_1LE0LA_1RF0LB_0LE0RG_0RC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_05 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RD_1RF0RE_1LD0LA_1LE1RD_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD0LD_1LF0LE_1RD0RA_1RE1LD_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_06 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LE1LD_1LB1LE_0RF1RA_---0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RE1RD_1RB1RE_0LF1LA_---0LA_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_07 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_1RE1RF_0RC1LB_1LF0LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LB_1RE0RA_0RC1RF_1LF0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RF0LD_0RD1LE_1RB0LA_1LC1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LF0RD_0LD1RE_1LB0RA_1RC1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_10 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD1RC_1RE0LD_0LF1RA_---1LB_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD1LC_1LE0RD_0RF1LA_---1RB_0LC0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1LF_1LA1LE_---0LA_1LA0RE_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1RF_1RA1RE_---0RA_1RA0LE_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_12 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB1LA_---0RE_1LF0RG_0LF1RA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RB1RA_---0LE_1RF0LG_0RF1LA_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_13 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RG_0RE0RC_1LF---_0LF1RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LG_0LE0LC_1RF---_0RF1LA_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_14 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD0RA_1RA1LE_---1LF_1LD0LF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD0LA_1LA1RE_---1RF_1RD0RF_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_15 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LG1LD_1LE0LD_0RA0LC_1RB0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_0RG1RD_1RE0RD_0LA0RC_1LB0LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_16 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0LA_0LD1RC_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0RA_0RD1LC_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_17 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RA_1LE0LF_---1LF_0LG0RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD1LA_1RE0RF_---1RF_0RG0LG_1RB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_18 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0RB_0LE1LG_1RG1RF_0LD---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD0LB_0RE1RG_1LG1LF_0RD---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_19 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1RC1LE_0RA0LB_0LF0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_1LC1RE_0LA0RB_0RF0RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_20 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF1RD_0LB1LE_0RG0LD_0LE---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF1LD_0RB1RE_0LG0RD_0RE---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_21 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1RD_1LG1RE_1LF0RE_1LD0LA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1LD_1RG1LE_1RF0LE_1RD0RA_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6118_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1LE0LC_1RF0RC_1RG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA0RD_1RE0RC_1LF0LC_1LG0LB_0RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6118_23 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LB_0RE1LG_---0RB_1RA0LB_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1RB_0LE1RG_---0LB_1LA0RB_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6118_24 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LF0RB_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RF0LB_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
