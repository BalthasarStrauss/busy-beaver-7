(* CTL7D_4261.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4261) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1LF_0LE0RB_1LG1LA_---0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1RF_0RE0LB_1RG1RA_---0RE_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4261_01 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_02 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0LA_1LE0RD_0RC0LB_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0RA_1RE0LD_0LC0RB_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_03 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RA_1LE0LF_0LA0RG_1RE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LA_1RE0RF_0RA0LG_1LE0RF_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_04 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_0RF0LC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_0LF0RC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_05 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LE0RD_1LB1RD_1RE0RF_1RC0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RA_1RE0LD_1RB1LD_1LE0LF_1LC0RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_06 : ~halts (TM_from_str "1RB1LG_0LC1LD_---0RD_1LE1RG_1LF1LG_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_---0LD_1RE1LG_1RF1RG_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_07 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RA1LA_1RE0LB_0RF0RG_0RB---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1LA1RA_1LE0RB_0LF0LG_0LB---_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LF_1LE1RE_0LC1RA_1LG1RC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RF_1RE1LE_0RC1LA_1RG1LC_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1RE1RG_1LF0LG_1LD1RE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1LE1LG_1RF0RG_1RD1LE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RA_0LE---_0LD1RF_1LF0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LA_0RE---_0RD1LF_1RF0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_1LE1RB_1LF0LF_0LG0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_1RE1LB_1RF0RF_0RG0RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_0RD0LC_1LE0RB_1LC1LF_1LA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_0LD0RC_1RE0LB_1RC1RF_1RA---_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_13 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RF1LD_---0LE_1RC0LC_1LA0LG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1LF1RD_---0RE_1LC0RC_1RA0RG_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_14 : ~halts (TM_from_str "1RB1LG_1LC---_0RD0LD_1LB1RE_1RF0RE_1LF0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LD0RD_1RB1LE_1LF0LE_1RF0RA_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_15 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LD0LB_0LE0LG_1RE0RF_1RA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RD0RB_0RE0RG_1LE0LF_1LA1RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_1LC0LF_---0RA_1LA1LC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE0RD_1RC0RF_---0LA_1RA1RC_1LE1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_17 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_18 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RB1LD_1LE0LC_1RF1LA_1RB1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LB1RD_1RE0RC_1LF1RA_1LB1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RG1LD_0LE---_1LF0LB_1RG0RC_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LG1RD_0RE---_1RF0RB_1LG0LC_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_20 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_0LE0LD_1RE0RF_1LB1RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_0RE0RD_1LE0LF_1RB1LF_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_21 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_0RE1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_0LE1RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_22 : ~halts (TM_from_str "1RB1LG_1LC1RD_---0RD_0RE1LA_1RF1LE_1LG0RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_---0LD_0LE1RA_1LF1RE_1RG0LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4261_23 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD1LB_0RF1RE_1LF0LF_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD1RB_0LF1LE_1RF0RF_1LA1LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4261_24 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RF_0LF1LE_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LF_0RF1RE_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
