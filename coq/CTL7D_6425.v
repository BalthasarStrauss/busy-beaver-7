(* CTL7D_6425.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6425) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0LD_1LE1LA_1RF0LB_0RB1RG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RF0RD_1RE1RA_1LF0RB_0LB1LG_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1LB0LE_0RF0LG_0RD1RA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RE0RD_1RB0RE_0LF0RG_0LD1LA_1LE1RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_02 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LB_1LE1RD_1LC1LF_0LG0LE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0LD0RB_1RE1LD_1RC1RF_0RG0RE_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LD0LE_0RF0LA_0LF1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RD0RE_0LF0RA_0RF1LG_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LE_0LD1RA_0RB1LF_0LG0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RE_0RD1LA_0LB1RF_0RG0LB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1LE_1LG0RA_0RB0LC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LF_0RE1RE_1RG0LA_0LB0RC_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LF_1LD0LE_0LE1RA_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RF_1RD0RE_0RE1LA_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RA_0LE0RF_0RF0LF_0RB0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LA_0RE0LF_0LF0RF_0LB0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_08 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RB_0LE1LB_1LF1LA_0LD0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LB_0RE1RB_1RF1RA_0RD0LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_09 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LE0RC_0LF0RA_1LG0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1RE0LC_0RF0LA_1RG0LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB0RD_1LF0RG_0LC0RG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB0LD_1RF0LG_0RC0LG_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_1RA0LG_0RF0LD_0LD0RD_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF0RD_1LA0RG_0LF0RD_0RD0LD_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RA_0RE0LE_1RA0LF_1RG0LD_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LA_0LE0RE_1LA0RF_1LG0RD_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_14 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD1LE_1LA0RC_1LF---_0RC0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD1RE_1RA0LC_1RF---_0LC0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_15 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LA_1LE0RB_1RF1RE_1LA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RA_1RE0LB_1LF1LE_1RA1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6425_16 : ~halts (TM_from_str "1RB0LC_0LC---_---0RD_1LE1LA_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_---0LD_1RE1RA_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_17 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_18 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_19 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1RE_0RC1LB_1RC0RF_1RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD1LE_0LC1RB_1LC0LF_1LG0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0RF1RB_0LG0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_0LF1LB_0RG0LF_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_21 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0RF1RB_0LG1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_0LF1LB_0RG1RG_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LG1LB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LB_0RG1RB_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RB1LD_0LE1LA_1RE0LF_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LB1RD_0RE1RA_1LE0RF_0LF0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6425_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1RC_---1LE_1LF0RB_0RG0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1LC_---1RE_1RF0LB_0LG0RE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
