(* CTL7D_6247.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6247) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_00 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_0RB0LE_1LF1LA_0RE0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RD1LD_0LB0RE_1RF1RA_0LE0RG_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RB_0LE0RB_1LG1LF_1RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LB_0RE0LB_1RG1RF_1LG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LC_0LD1RA_1RE1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RC_0RD1LA_1LE1RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6247_03 : ~halts (TM_from_str "1RB---_1LC0LA_1RF1LD_1LE0RF_0LB1LG_1RD0RF_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF1RD_1RE0LF_0RB1RG_1LD0LF_0RG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_04 : ~halts (TM_from_str "1RB---_1LC0LD_0RG1LA_0RA1LE_1RF1LF_0LB0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LG1RA_0LA1RE_1LF1RF_0RB0LG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LA1LD_0RB0LE_1RF1LG_0RD1RB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RA1RD_0LB0RE_1LF1RG_0LD1LB_0LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RD_1LF1LB_0RB0RE_0LG0LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LD_1RF1RB_0LB0LE_0RG0RA_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RE_1LD0RE_1LG1LF_0LF1RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LE_1RD0LE_1RG1RF_0RF1LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_1LE0RB_0LD1LF_0LG0LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LC_1RE0LB_0RD1RF_0RG0RA_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RE_1LE0RB_1LF1RC_0LB1LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LE_1RE0LB_1RF1LC_0RB1RG_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_10 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RA_1LE0LD_1RF1LF_0RB0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LA_1RE0RD_1LF1RF_0LB0LG_1LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_0LD0LF_0LG0LA_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_0RD0RF_0RG0RA_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6247_12 : ~halts (TM_from_str "1RB0LA_0LC1LC_0RD1RC_1LE0LG_1LF---_1LA1LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RC_0LD1LC_1RE0RG_1RF---_1RA1RG_0LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_13 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RF1LD_0LE0LG_0LC1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0LF1RD_0RE0RG_0RC1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6247_14 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RA_0LE0LD_1LA1RF_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LA_0RE0RD_1RA1LF_0LA1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_15 : ~halts (TM_from_str "1RB0LC_0LC---_0LB1RD_1RE0LG_1LA0RF_0RD0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_0RB1LD_1LE0RG_1RA0LF_0LD0LF_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_16 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1RE---_1LF0RE_0RA0LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD0RF_1LE---_1RF0LE_0LA0RG_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_17 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0RA_1LE0LF_0RC0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD0LA_1RE0RF_0LC0RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0LF1RG_1LF1LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_0RF1LG_1RF1RB_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LG_0RD1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RG_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0LE1LG_0LE1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_21 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0LE1RG_0LF1LB_0RF1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_0RE1LG_0RF1RB_0LF1LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LD_0RB1LF_1RA0RG_0RE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RD_0LB1RF_1LA0LG_0LE0RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_23 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_1RE---_1RB1RC_0LF0LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_1LE---_1LB1LC_0RF0RG_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6247_24 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RC_0LE1LF_0RA0RC_1LG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LC_0RE1RF_0LA0LC_1RG1RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
