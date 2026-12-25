(* CTL7D_246.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 246) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_0LE0LF_0RF0RF_1LA1RF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_0RE0RF_0LF0LF_1RA1LF_0LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_0LE0LF_1RD0RF_1LA1RF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_0RE0RF_1LD0LF_1RA1LF_0LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD0LC_1RE1LG_0RF---_0RB0RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0RD0RC_1LE1RG_0LF---_0LB0LA_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RC1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LC1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RF0LD_1LE0RG_1LC1LG_---1RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LF0RD_1RE0LG_1RC1RG_---1LG_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RG1LD_0LE0LB_1LF0RE_1LB---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LG1RD_0RE0RB_1RF0LE_1RB---_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LB1LE_1RF0LD_0RA0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_0RB1RE_1LF0RD_0LA0LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_07 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0LE_1RG0LC_0LF0RA_1RC1LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD0RE_1LG0RC_0RF0LA_1LC1RE_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_08 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1RC_0LE0LD_1RF1LE_1RE0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD1LC_0RE0RD_1LF1RE_1LE0LG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_09 : ~halts (TM_from_str "1RB0LB_1RC0LA_0LD0RC_0RF1RE_1LB---_1RG1RE_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0RD0LC_0LF1LE_1RB---_1LG1LE_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_246_10 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD---_1RE1RB_1RF0LB_1RG1LF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD---_1LE1LB_1LF0RB_1LG1RF_1RF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_11 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RG_0LE1RB_1RF---_1LA1LC_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LG_0RE1LB_1LF---_1RA1RC_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_12 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LF_1RE---_0RF0RG_1LG1RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RF_1LE---_0LF0LG_1RG1LB_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_1RE---_1RG1RF_1RA0LC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB0LD_1LE---_1LG1LF_1LA0RC_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_14 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_1RE0RF_0LG1RF_1RC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB0LD_1LE0LF_0RG1LF_1LC0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_15 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RE1LB_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LE1RB_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_16 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD0RE_0RF1LE_0RG0LD_1RA---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RB_1RD0LE_0LF1RE_0LG0RD_1LA---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_17 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RF_1LA0LE_0RD0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LF_1RA0RE_0LD0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_18 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RD_0LE0RF_0LC---_1LG1RF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LD_0RE0LF_0RC---_1RG1LF_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_19 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RD_0LE0RF_0LC---_1LG1RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LD_0RE0LF_0RC---_1RG1LF_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_20 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RE_1LF0RB_0RF0RG_1LA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LE_1RF0LB_0LF0LG_1RA1LF_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_21 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD---_1RE0LE_1RA0RF_1LC1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD---_1LE0RE_1LA0LF_1RC1LG_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_22 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RG_1RE0LE_1RA0RF_1LC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LG_1LE0RE_1LA0LF_1RC1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_23 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1RG_1RE0LE_1RA0RF_1LC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD1LG_1LE0RE_1LA0LF_1RC1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_246_24 : ~halts (TM_from_str "1RB0LB_1RC0LE_0LD1RF_1RA1LD_0RA0LA_0RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0RD1LF_1LA1RD_0LA0RA_0LG1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
