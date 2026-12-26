(* CTL7D_1681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_00 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0LD_1RE1LE_1RF1LD_0LD1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD0RD_1LE1RE_1LF1RD_0RD1LG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_01 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0RG_0LF0LD_1LA0RC_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0LG_0RF0RD_1RA0LC_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RG_1LE0LD_0LF1LC_1RA1RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LG_1RE0RD_0RF1RC_1LA1LC_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1681_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LC_1LE1LC_1LA1LF_0LD0LB_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RC_1RE1RC_1RA1RF_0RD0RB_1LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_0RE1LE_1RF1RB_1LD0LF_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_0LE1RE_1LF1LB_1RD0RF_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_05 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE0LD_0RC1LC_0RA1RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LF_1RE0RD_0LC1RC_0LA1LG_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_06 : ~halts (TM_from_str "1RB---_1LB1RC_0LD1RD_1LE0RA_0LG0LF_1RE1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RD1LD_1RE0LA_0RG0RF_1LE1RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_07 : ~halts (TM_from_str "1RB---_1LC0LA_0LE0LD_1RE1LB_0RF0LF_1RG0RE_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0RE0RD_1LE1RB_0LF0RF_1LG0LE_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RD0RE_1RF0RA_0RG1RE_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LD0LE_1LF0LA_0LG1LE_1RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_09 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1RF1RC_1RG0RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1LF1LC_1LG0LF_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_10 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1LD_0LE1RE_1RC0LB_1LC0RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LF1RD_0RE1LE_1LC0RB_1RC0LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LB1LC_0RG0RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE0RD_1RB1RC_0LG0LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_12 : ~halts (TM_from_str "1RB---_1LC0LE_0RE0RD_0RC1LE_0LF1RF_1LG1RD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LE0LD_0LC1RE_0RF1LF_1RG1LD_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_13 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LD_1LE0LB_1RB0LC_0RE0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD0RD_1RE0RB_1LB0RC_0LE0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_14 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1LC_0RE1RG_1RF1RB_0RA1RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1RC_0LE1LG_1LF1LB_0LA1LE_0LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_15 : ~halts (TM_from_str "1RB---_1LC0LF_1RD1LC_1RE0RC_1LF1RG_1LB0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD1RC_1LE0LC_1RF1LG_1RB0RF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_16 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1RD_1LF1RC_1LB1RA_0LG1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1LD_1RF1LC_1RB1LA_0RG1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_17 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_1RE1RG_1LB0RC_1RE0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_1LE1LG_1RB0LC_1LE0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_18 : ~halts (TM_from_str "1RB---_1LC0RA_1RC1LD_0RE1LF_1RG0LB_1LE0RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LC1RD_0LE1RF_1LG0RB_1RE0LG_0LF1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_19 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0RD_1RE0LE_0RB0LF_1LG1LA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0LD_1LE0RE_0LB0RF_1RG1RA_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_20 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_0RA0LE_1RF0LB_0RG1LA_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RC_0LA0RE_1LF0RB_0LG1RA_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_21 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_0RA0LE_1RF0LB_0RG1LC_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RC_0LA0RE_1LF0RB_0LG1RC_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_22 : ~halts (TM_from_str "1RB---_1LC0RD_1RA1LD_1LE1RG_0LF0LE_1RF0LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LA1RD_1RE1LG_0RF0RE_1LF0RG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_0LE1LB_0RA0RF_0LG0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_0RE1RB_0LA0LF_0RG0LG_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1681_24 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_0LE1LE_1RF0LC_0LD0RA_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_0RE1RE_1LF0RC_0RD0LA_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
