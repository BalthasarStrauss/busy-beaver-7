(* CTL7D_6235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_00 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_1RA1RE_0LC1LF_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_1LA1LE_0RC1RF_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_01 : ~halts (TM_from_str "1RB1LD_0LC---_0LC1RD_0RE0RD_1LB1LF_1LG1LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0RC1LD_0LE0LD_1RB1RF_1RG1RA_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_02 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA0RC_1LE1LC_0LF---_0LA0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA0LC_1RE1RC_0RF---_0RA0LG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_03 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RE1LA_0LE0RB_0LG0LF_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LE1RA_0RE0LB_0RG0RF_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_04 : ~halts (TM_from_str "1RB1LE_0LC---_0RC1RD_1LA1RE_1LF0RG_1RE0LB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LC1LD_1RA1LE_1RF0LG_1LE0RB_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA1RA_1LF0LA_0LG0RD_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LC_1RA1LA_1RF0RA_0RG0LD_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6235_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RE_0LE0LF_0RF0LB_0LA0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LE_0RE0RF_0LF0RB_0RA0LB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_07 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_1LD0RA_0LE1RA_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LF_1RD0LA_0RE1LA_1RG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_0LD1RA_0RF0RB_0RC1LG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_0RD1LA_0LF0LB_0LC1RG_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_09 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_0LD1RA_1LE0LD_0RG0RF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_0RD1LA_1RE0RD_0LG0LF_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_11 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RC_1RE0LE_1LE0RA_0LG0RA_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LC_1LE0RE_1RE0LA_0RG0LA_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1LG1RA_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1RG1LA_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LD1RC_0RC0LE_1LB0LF_0LG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RD1LC_0LC0RE_1RB0RF_0RG0LD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RB_---1LE_1RG0RA_0RB0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LB_---1RE_1LG0LA_0LB0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_15 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1LE1RD_0LF1LC_1LC---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1RE1LD_0RF1RC_1RC---_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_16 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_0LE0RG_1LF1RE_0LD0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LB_0RE0LG_1RF1LE_0RD0RG_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_17 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RE_1LC0LG_1LF1RC_1LB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LE_1RC0RG_1RF1LC_1RB1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_18 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LE0RD_0RE1RD_1LC0LF_0LA0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1RE0LD_0LE1LD_1RC0RF_0RA0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_19 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LC1RD_0RB0RE_0RD0RF_1LA---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RC1LD_0LB0LE_0LD0LF_1RA---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RG_0RB1LD_0RA1RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LG_0LB1RD_0LA1LF_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_1RA1LG_0LC0LF_---1RA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_1LA1RG_0RC0RF_---1LA_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RD0RA_1LG1LF_1RD1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LD0LA_1RG1RF_1LD1RE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF0LA_1LG1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF0RA_1RG1RG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6235_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0RE---_1LF0LA_1LG0LA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0LE---_1RF0RA_1RG0RA_1RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
