(* CTL7D_6136.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6136) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1LF_1RE1LG_1LB1LD_0RE0RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1RF_1LE1RG_1RB1RD_0LE0LF_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_01 : ~halts (TM_from_str "1RB---_0LC1RA_0LB1RD_0RE0RE_1RF0RG_1LF1LB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_0RB1LD_0LE0LE_1LF0LG_1RF1RB_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6136_02 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE0RA_1LF1RF_1RC0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE0LA_1RF1LF_1LC0RG_1RC0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RG_0LD1RA_1LF1RF_1LF1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LG_0RD1LA_1RF1LF_1RF1RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_04 : ~halts (TM_from_str "1RB---_0RC0RD_0RD1LA_0RE0LC_1LF1RE_1LD1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0LD1RA_0LE0RC_1RF1LE_1RD1RG_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_05 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LG_1LE1LA_0LE1RC_1RD0RB_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RG_1RE1RA_0RE1LC_1LD0LB_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6136_06 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1RF_1LE1RD_0LE0LF_0RA0LB_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD1LF_1RE1LD_0RE0RF_0LA0RB_1RF1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_07 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RA_1LD0LE_1LF0LD_1RB0RC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LA_1RD0RE_1RF0RD_1LB0LC_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0RA1LE_1RF1LF_0LB0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RA_0LA1RE_1LF1RF_0RB0LG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_09 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0RC_1LE0RD_1LF1LB_1LG1LA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0LC_1RE0LD_1RF1RB_1RG1RA_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LC1RD_0RE0RD_0RB0LG_0LA0RF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RC1LD_0LE0LD_0LB0RG_0RA0LF_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LB0LD_1RD1RA_0LE1RF_1LG0RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RB0RD_1LD1LA_0RE1LF_1RG0LA_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LA_0RG0LE_0LE1RA_1LF0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RA_0LG0RE_0RE1LA_1RF0LC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RB_1RG0LE_1LG1LF_0LC1LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LB_1LG0RE_1RG1RF_0RC1RA_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0LD_0LD1RA_0RF0RE_1RG0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RC0RD_0RD1LA_0LF0LE_1LG0RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_15 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0LA_0LD1RE_0RC0RF_0RE1RG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0RA_0RD1LE_0LC0LF_0LE1LG_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_16 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RG_1LE0RD_1LF0LB_0LE0LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0LD0LG_1RE0LD_1RF0RB_0RE0RG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_17 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RE_1LA0LF_1LG1RC_0RF0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LE_1RA0RF_1RG1LC_0LF0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_18 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RF_0RC0LE_1RF0LD_1RA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LF_0LC0RE_1LF0RD_1LA0LF_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_19 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LF_0RE0RD_1LE1RF_1LD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RF_0LE0LD_1RE1LF_1RD1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1LB_0RE1RF_0LF1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0RE1RB_0LE1LF_0RF1LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_21 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD---_0LD0LE_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD---_0RD0RE_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1RD0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_0LD1RA_1LF---_0RG0RB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LE_0RD1LA_1RF---_0LG0LB_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6136_24 : ~halts (TM_from_str "1RB0LD_0RC1LC_0RD1LA_0RE0RG_1LF---_0LF1RA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_0LD1RA_0LE0LG_1RF---_0RF1LA_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
