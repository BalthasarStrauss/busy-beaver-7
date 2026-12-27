(* CTL7D_2483.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2483_00 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RF_1LE0RC_0LG0LA_0RC0LE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0RD1LF_1RE0LC_0RG0RA_0LC0RE_1RB1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_01 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LF_1LE0LE_1RD1LA_---1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RF_1RE0RE_1LD1RA_---1RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_02 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_03 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LD1RC_0RF0LE_1LB1LG_0RA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RD1LC_0LF0RE_1RB1RG_0LA1RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_04 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RG0LD_1RE---_0RF0LB_0RG0RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_0LG0RD_1LE---_0LF0RB_0LG0LB_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD0LC_1LB1RF_---1LB_0LF0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD0RC_1RB1LF_---1RB_0RF0LG_0LA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_06 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LE0RG_1LC1RF_---1LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RE0LG_1RC1LF_---1RD_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_07 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_0RA1RF_1RG1RF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_0LA1LF_1LG1LF_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0LF1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0RF1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1RE---_1RF1LB_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1LE---_1LF1RB_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_10 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA0LG_1LE0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RF0RD_1LE0LB_1LA0RG_1RE0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_0RE0RA_1LF1RG_1LB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_0LE0LA_1RF1LG_1RB0RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RA_1LE1RF_1LB0LF_0LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD1LA_1RE1LF_1RB0RF_0RE0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_13 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA0RG_1RE0LE_0RC1LF_---0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RA0LG_1LE0RE_0LC1RF_---0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_14 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_15 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1RD_1LE---_0RG0LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1LD_1RE---_0LG0RF_1RB0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_16 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD1LC_1RA0LB_0RG0LB_0LC---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD1RC_1LA0RB_0LG0RB_0RC---_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_17 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1LB1LF_1RA1LG_---0RB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1RB1RF_1LA1RG_---0LB_0RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_18 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1LA1LG_1RB0RF_1LB0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD1RC_1RA1RG_1LB0LF_1RB0RC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_19 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_20 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD1LE_1LB0RA_0LF---_1LG0LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD1RE_1RB0LA_0RF---_1RG0RE_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD1LG_1LE---_1LF0LE_0RB0LC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD1RG_1RE---_1RF0RE_0LB0RC_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_22 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LC0LF_1RG0LD_1RD1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD1LA_0RC0RF_1LG0RD_1LD1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_23 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0LB_1LF1RG_0LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0RB_1RF1LG_0RA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2483_24 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD---_0RE0LG_0RF0LD_1LG1RD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD---_0LE0RG_0LF0RD_1RG1LD_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
