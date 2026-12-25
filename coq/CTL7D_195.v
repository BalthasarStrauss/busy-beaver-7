(* CTL7D_195.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 195) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1RC_1LE1LD_1RB0LC_0RA1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1LC_1RE1RD_1LB0RC_0LA1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LC1LB_1RA1LF_1RG0RC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_0RC1RB_1LA1RF_1LG0LC_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LC1RB_1RF0RG_0RE1RB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_0RC1LB_1LF0LG_0LE1LB_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_03 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0RE_0LC1RC_1RG1LB_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_1RE0LE_0RC1LC_1LG1RB_0LG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LB_0LE1LD_1RA0LB_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RB_0RE1RD_1LA0RB_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_05 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LC_0RE0LE_1RA1RC_0LF1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RC_0LE0RE_1LA1LC_0RF1RG_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LC_0RE0LE_1RA1RC_0LF1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RC_0LE0RE_1LA1LC_0RF1RG_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LC_0RE0LE_1RA1RC_0LF1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RC_0LE0RE_1LA1LC_0RF1RG_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LC_0RE0LE_1RA1RG_0LF1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RC_0LE0RE_1LA1LG_0RF1RG_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_195_09 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0LE1LG_1LA0LF_1RB0LC_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_0RE1RG_1RA0RF_1LB0RC_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RG0LD_1RE0LC_0LE1RA_1RG1RD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG0RD_1LE0RC_0RE1LA_1LG1LD_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_12 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1RE0LF_1RF0LE_1RA0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1LE0RF_1LF0RE_1LA0LG_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_0RE0LF_0LB1LA_0LE0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_0LE0RF_0RB1RA_0RE0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE1LA_0LC1RF_0RD0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE1RA_0RC1LF_0LD0RG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LD_1LE0LD_0LF0LE_0RA1RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RD_1RE0RD_0RF0RE_0LA1LG_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LB1RB_1RB0LG_1RD0RD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RB1LB_1LB0RG_1LD0LD_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_17 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LB1RB_1RC0LG_1RD0RD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RB1LB_1LC0RG_1LD0LD_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_1RE0LB_1RA1RF_1LB1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG1RD_1LE0RB_1LA1LF_1RB1LG_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE0LG_1LF0LA_1RB0LE_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE0RG_1RF0RA_1LB0RE_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0RE1LD_0RC0LC_0LF1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0LE1RD_0LC0RC_0RF1RG_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0RE1LD_0RC0LC_0LF1LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0LE1RD_0LC0RC_0RF1RG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0RE1LD_0RC0LC_0LF1LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0LE1RD_0LC0RC_0RF1RG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_23 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_0LB0LE_0LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_0RB0RE_0RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_195_24 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_0LB0LE_0LG0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_0RB0RE_0RG0LG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
