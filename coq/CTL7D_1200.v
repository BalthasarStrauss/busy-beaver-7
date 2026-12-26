(* CTL7D_1200.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1200) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_00 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1LD_0RB0RF_1RD0RC_1RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA1RD_0LB0LF_1LD0LC_1LG0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_01 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RC_1RE0LG_0RF0LE_1RG0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LC_1LE0RG_0LF0RE_1LG0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_02 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LD_1RE0LC_1RG0RF_0LF1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RD_1LE0RC_1LG0LF_0RF1RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1200_03 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RC_0LE1RF_1LF0RD_1LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LC_0RE1LF_1RF0LD_1RA1LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_04 : ~halts (TM_from_str "1RB0LA_0RC0RB_0RD0RF_1LD0LE_1LF1LG_1LA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_0LD0LF_1RD0RE_1RF1RG_1RA1LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1200_05 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD1LG_1LE0LG_0RB0LD_1RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD1RG_1RE0RG_0LB0RD_1LE---_1LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1200_06 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RF_1LD1LA_---0RC_0LD1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD0LF_1RD1RA_---0LC_0RD1LG_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_0LC0LE_0RF1RG_1LA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_0RC0RE_0LF1LG_1RA1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0LE_0RF1RG_1LA1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0RE_0LF1LG_1RA1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_09 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LA1LD_0LE0LC_0RA1RB_1RG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RA1RD_0RE0RC_0LA1LB_1LG1LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1200_10 : ~halts (TM_from_str "1RB0LA_1LC1RC_1LA1RD_1LE0RB_0LB0LF_---1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_1RA1LD_1RE0LB_0RB0RF_---1RG_1RD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_11 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RB_1LE1RG_0LF0LE_1RC1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LB_1RE1LG_0RF0RE_1LC1RG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_12 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RG_1LE0RB_0LF0RF_0LG1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LG_1RE0LB_0RF0LF_0RG1RE_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_13 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LD1RG_1LE0LD_0RB1LE_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1RD1LG_1RE0RD_0LB1RE_1LE---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_14 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0RA_0RF1LE_0LF0LB_0RG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0LA_0LF1RE_0RF0RB_0LG---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_15 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RA_---0LE_0LG0LF_0LE0LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD1LA_---0RE_0RG0RF_0RE0RD_1LG0LB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_16 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RD_1LA1LB_1RG0LF_---0LD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0LD_1RA1RB_1LG0RF_---0RD_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_17 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD0RD_1RF1LE_1LC0LE_0RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD0LD_1LF1RE_1RC0RE_0LG---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1200_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RD_1RF1LE_1RC0LA_0RC1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LD_1LF1RE_1LC0RA_0LC1LA_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_19 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_1RC1LF_0RA1LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_1LC1RF_0LA1RE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_20 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LC0LA_---0RF_1RF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RC0RA_---0LF_1LF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_21 : ~halts (TM_from_str "1RB0LB_0LC1LG_---1LD_1RE0LG_1RF1RE_1LD0RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_---1RD_1LE0RG_1LF1LE_1RD0LD_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_22 : ~halts (TM_from_str "1RB0LB_0LC1LG_0LF1LD_1RE1LC_1LB0RC_0RD---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_0RF1RD_1LE1RC_1RB0LC_0LD---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_23 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LG1LD_1RE0LA_0RF0RD_0LC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1RG1RD_1LE0RA_0LF0LD_0RC1LA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1200_24 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RC_0LA1LE_0RB1LF_0LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LC_0RA1RE_0LB1RF_0RG0RD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
