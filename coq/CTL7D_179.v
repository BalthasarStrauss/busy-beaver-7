(* CTL7D_179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_00 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0LE1LG_1LF0LD_0LA1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0RE1RG_1RF0RD_0RA1LG_0LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_01 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0RE0LC_1LB1LF_1LE0LD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0LE0RC_1RB1RF_1RE0RD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_02 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0RE0LC_1LB1LF_1LE0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0LE0RC_1RB1RF_1RE0LG_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_03 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0RE0LC_1LB1LF_1LE1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0LE0RC_1RB1RF_1RE1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_04 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_0RE0LC_1LB1LF_1LE1RD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_0LE0RC_1RB1RF_1RE1LD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_05 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB0LF_0RC0RD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB0RF_0LC0LD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB0LF_0RC0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB0RF_0LC0LG_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_07 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB0LF_0RC1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB0RF_0LC1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_08 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB0LF_0RC1LF_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB0RF_0LC1RF_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_09 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB1LF_1LE0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB1RF_1RE0LG_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_10 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1LB1LF_1LE1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1RB1RF_1RE1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_11 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LC_1RE1LF_1LE1LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RC_1LE1RF_1RE1RB_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_179_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE0LF_1LB0RF_1RE0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LG_0RE0RF_1RB0LF_1LE0RF_1LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_13 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RF_1RE1LD_0RF0LE_1LB1RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD1LF_1LE1RD_0LF0RE_1RB1LG_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_14 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LF_1LD0LE_1RA1RD_0LG1LC_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RF_1RD0RE_1LA1LD_0RG1RC_0RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_15 : ~halts (TM_from_str "1RB---_0RC0LC_1LC0LD_1RE0LF_0RF1RG_1RA1LD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RC0RD_1LE0RF_0LF1LG_1LA1RD_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_16 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LF_0LE1LE_1RF0LD_0RG0RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RF_0RE1RE_1LF0RD_0LG0LC_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_17 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1RE0LB_1RA1RF_1LC0RD_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LG_1LE0RB_1LA1LF_1RC0LD_0RE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_18 : ~halts (TM_from_str "1RB---_0RC0LD_1LC1RB_1LA1LE_1RF1LD_0RG1LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RC1LB_1RA1RE_1LF1RD_0LG1RF_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_179_19 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_0RE1RA_1RF1LA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_0LE1LA_1LF1RA_1RG0RG_1LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_20 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LE_1LE0RF_1LC0LC_1RG1RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RE_1RE0LF_1RC0RC_1LG1LE_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_21 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RD_1LE0RG_1RE0LF_0LE0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LD_1RE0LG_1LE0RF_0RE0LA_0RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_22 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LG_1LE0LF_0LB0LD_1LC0RA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RG_1RE0RF_0RB0RD_1RC0LA_1LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_23 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LG_1LE0LF_0LB0LD_1LC0RA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RG_1RE0RF_0RB0RD_1RC0LA_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_24 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RF_1LE0LD_1LB1LE_1RA1RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LF_1RE0RD_1RB1RE_1LA1LG_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
