(* CTL7D_5761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0LF1LB_1RA0RC_1RD0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_0RF1RB_1LA0LC_1LD0LB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1LA_1RE0LE_1RF1LC_0RB---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1RA_1LE0RE_1LF1RC_0LB---_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RD_1RF0LE_1LG0LD_0RB---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LD_1LF0RE_1RG0RD_0LB---_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD---_0LB1LE_1LF1LC_0RA0LC_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD---_0RB1RE_1RF1RC_0LA0RC_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5761_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RE_0RF0LE_1LD1LE_---0RB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LE_0LF0RE_1RD1RE_---0LB_1LF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_05 : ~halts (TM_from_str "1RB1LA_0LC0RC_---1LD_1RE0RA_1LA1RF_1RD0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LC_---1RD_1LE0LA_1RA1LF_1LD0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_06 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LG1LD_0LE0RF_1LA0LB_1RC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1RG1RD_0RE0LF_1RA0RB_1LC1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_07 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RG0LE_1LE1RF_---0RD_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LG0RE_1RE1LF_---0LD_0LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG1RE_1LE0LF_0RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LG1LE_1RE0RF_0LB1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF0LD_0LE0LG_0RF1LD_0RB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF0RD_0RE0RG_0LF1RD_0LB0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_10 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RA_---0LE_1RB0LB_0RG1LF_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LA_---0RE_1LB0RB_0LG1RF_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_11 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RB_1RG1LE_---0LA_0RC1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LB_1LG1RE_---0RA_0LC1RF_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5761_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB1RB_1RF1LE_0LA0LA_---0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RB1LB_1LF1RE_0RA0RA_---0LG_0LB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_13 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RE1RD_1RE1RG_1LF0RA_0RG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LE1LD_1LE1LG_1RF0LA_0LG1RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_14 : ~halts (TM_from_str "1RB1LB_0LC0LD_1RF1RD_0LE1LF_---0RF_0RG1LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RD_1LF1LD_0RE1RF_---0LF_0LG1RA_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_15 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_1LE---_1LC0RB_1RG1RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_1RE---_1RC0LB_1LG1LB_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_16 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RF0RD_0RE1LA_1LF0LD_0RG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RE_1LF0LD_0LE1RA_1RF0RD_0LG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_17 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RC_1LE0RE_1LF1LE_1LG0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LC_1RE0LE_1RF1RE_1RG0LG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_18 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD---_0LD1RA_0RF0RG_1LG1RD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD---_0RD1LA_0LF0LG_1RG1LD_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_19 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LB0RD_0RE0RC_1LE1LF_---1LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_1RB0LD_0LE0LC_1RE1RF_---1RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_20 : ~halts (TM_from_str "1RB1LB_1LC---_0LE0LD_0LB0LD_0RF0RB_0RG1RF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RE0RD_0RB0RD_0LF0LB_0LG1LF_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_21 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1RG1RC_1LG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1LG1LC_1RG0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5761_22 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_0LE0LA_1RA1LF_---0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LB_0RE1RD_0RE0RA_1LA1RF_---0RG_0RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_23 : ~halts (TM_from_str "1RB1LB_1LC1RC_0RF1LD_0RE0LA_1LA1RE_---0RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_0LF1RD_0LE0RA_1RA1LE_---0LG_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5761_24 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA1LF_0LG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA1RF_0RG0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
