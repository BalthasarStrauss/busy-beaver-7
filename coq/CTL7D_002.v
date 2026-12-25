(* CTL7D_002.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RC1LD_1LE1LD_0LF0LG_1RA0RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LC1RD_1RE1RD_0RF0RG_1LA0LB_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG0LA_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_02 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0LC_1LF1RE_1RD0LB_1RG0LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD0RC_1RF1LE_1LD0RB_1LG0RF_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_002_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_0RD0LE_1RB0LF_1LE0LE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_04 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LG_1LE1RF_0LC1RD_0RD1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RG_1RE1LF_0RC1LD_0LD1LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_05 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_1LE1RD_1RG1LF_0LD0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LG_1RE1LD_1LG1RF_0RD0RE_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RE_0RB0LE_1LC1LF_0RD---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LE_0LB0RE_1RC1RF_0LD---_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LE1LA_0RC1RA_0LC0LF_1LG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RE1RA_0LC1LA_0RC0RF_1RG---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_002_08 : ~halts (TM_from_str "1RB0LA_0LC1LB_0LD1LB_1RE---_0RE0RF_1LG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RB_0RD1RB_1LE---_0LE0LF_1RG0RB_0RG1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_002_09 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RD1LA_1RE---_1RF1RC_0RG0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_0LD1RA_1LE---_1LF1LC_0LG0LG_1RB1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
