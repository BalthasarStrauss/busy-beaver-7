(* CTL7D_3200.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3200) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_1RE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_1LE0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1RC_1LA1LA_1RF0LD_0LC0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1LC_1RA1RA_1LF0RD_0RC0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0LC_0LA1RA_1RF0LE_0LF0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD0RC_0RA1LA_1LF0RE_0RF0LC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3200_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LE1RD_1RG0RC_1LF1LA_0LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_0RE1LD_1LG0LC_1RF1RA_0RA0RE_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA1LD_1LC0RC_---0LF_1RG0LA_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LA1RD_1RC0LC_---0RF_1LG0RA_1LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LE1RA_1LF0LF_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LF_1RE1LA_1RF0RF_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RF_0RE---_1LB0LC_1LA0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LF_0LE---_1RB0RC_1RA0LG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD1RC_1LG0RE_1LA0LF_1LE1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD1LC_1RG0LE_1RA0RF_1RE1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RD_1LG0LA_1LA1LC_0LA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LD_1RG0RA_1RA1RC_0RA1LB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3200_09 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_1RB0LA_1LB1LG_0LG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_1LB0RA_1RB1RG_0RG0LD_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_1RA1LD_---1LF_0LG0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_1LA1RD_---1RF_0RG0RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RF_---1LA_0LA0LD_1RG0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LF_---1RA_0RA0RD_1LG0LA_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RA_1RB1LE_---1LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LA_1LB1RE_---1RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LB_1LE0RF_0LA1LD_---1LD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RB_1RE0LF_0RA1RD_---1RD_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_14 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1RC_1RF0LE_1LC1LE_1RA0RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RD1LC_1LF0RE_1RC1RE_1LA0LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_15 : ~halts (TM_from_str "1RB1LF_0LC0RF_0RC0LD_1LE1LG_1LA1LB_1RD0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0LC0RD_1RE1RG_1RA1RB_1LD0LE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_16 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LB1RD_1LB1RF_1LA0RB_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_0RB1LD_1RB1LF_1RA0LB_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1LC_0RB1RA_1RD0RD_0LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1RC_0LB1LA_1LD0LD_0RG0RA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3200_18 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LG_---0RA_1RE0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RG_---0LA_1LE0RA_1LD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_19 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LE1RG_0LF0LF_0LA0RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RE1LG_0RF0RF_0RA0LE_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_20 : ~halts (TM_from_str "1RB1LF_0RC---_1LB0RD_0RE0LA_1LE1RA_1LD0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RB0LD_0LE0RA_1RE1LA_1RD0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_21 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0RD_1RE1RG_1LF---_0LB1LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD0LD_1LE1LG_1RF---_0RB1RA_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_22 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RA_0LE---_1LG1LF_0LE0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LA_0RE---_1RG1RF_0RE0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3200_23 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA0LB_1RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA0RB_1LD0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3200_24 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RF_1LE0RG_0LA0LD_1LB0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LF_1RE0LG_0RA0RD_1RB0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
