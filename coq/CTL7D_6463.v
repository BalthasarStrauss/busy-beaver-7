(* CTL7D_6463.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6463) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_00 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6463_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RD_1LE---_0RB0LF_1LF1LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD1LD_1RE---_0LB0RF_1RF1RA_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LB0LD_1RD1RA_1LF0RE_1LC---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RB0RD_1LD1LA_1RF0LE_1RC---_1LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LF0LD_1RE0RD_0RA0LG_0LC1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RF0RD_1LE0LD_0LA0RG_0RC1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_04 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD0LF_1LB0LE_1LG0LD_---1RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD0RF_1RB0RE_1RG0RD_---1LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LE_---1LB_1LG1RF_0LF1RA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RE_---1RB_1RG1LF_0RF1LA_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LF_1RE---_1RB1RA_1LF0LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RF_1LE---_1LB1LA_1RF0RG_0LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_07 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD0RE_1LA0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_1RD0LE_1RA0RF_1RB1LC_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_08 : ~halts (TM_from_str "1RB1LC_1LA1RC_1LD0RE_1RC0LF_1LB1RC_0LG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1RD0LE_1LC0RF_1RB1LC_0RG---_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_09 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RF_1LE0LD_0RC0LA_0RG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LF_1RE0RD_0LC0RA_0LG1LB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_10 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_0RB0LE_1LA1LF_0LC---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_0LB0RE_1RA1RF_0RC---_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_0RG0LE_1LA1LF_0LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_0LG0RE_1RA1RF_0RC1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_12 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RA1LA_0LE0RB_0LG1LF_1RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LA1RA_0RE0LB_0RG1RF_1LG---_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_13 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RF1LA_0LE0RB_0LG0LF_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LF1RA_0RE0LB_0RG0RF_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_14 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RG1LA_0LE0RB_0LG0LF_0RB---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LG1RA_0RE0LB_0RG0RF_0LB---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_1LE1LB_1LE0LF_---1LG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RA_1RE1RB_1RE0RF_---1RG_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6463_16 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_0LA1LA_1RG1RF_0LD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LD_0RA1RA_1LG1LF_0RD0RA_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_17 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD0RC_1RE0LA_1LF1LC_1LF0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD0LC_1LE0RA_1RF1RC_1RF0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_18 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA0LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE0RF_1RB0LG_0RA0RF_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_19 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_1LD0RA_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_1RD0LA_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_20 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0LG_0LD1RA_1LE1RC_0RB0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0RG_0RD1LA_1RE1LC_0LB0LF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_21 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1LE_1LE---_1LG1LA_0RG1RF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1RE_1RE---_1RG1RA_0LG1LF_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_22 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6463_23 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD0RB_---1LE_1RG0RA_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD0LB_---1RE_1LG0LA_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6463_24 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LC_1LE0RD_0LA1LF_1LE0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RC_1RE0LD_0RA1RF_1RE0LB_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
