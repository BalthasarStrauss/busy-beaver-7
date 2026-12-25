(* CTL7D_536.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 536) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RE_1LE0LG_1LF0LF_1RG0LE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LE_1RE0RG_1RF0RF_1LG0RE_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_01 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RG1LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LG1RF_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RG0RD_1LE0LG_1LF1RF_0LC0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LG0LD_1RE0RG_1RF1LF_0RC0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LB_1LE1LG_1LA1RF_1LC0RE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RB_1RE1RG_1RA1LF_1RC0LE_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE1RA_1RF1RE_0LG1RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LD1RB_0LE1LA_1LF1LE_0RG1LD_0RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_05 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LA_0RE0RG_0RF1RE_1RG1RD_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RA_0LE0LG_0LF1LE_1LG1LD_1RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_0RE1LF_1LA0RB_0LA0LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RD_0LE1RF_1RA0LB_0RA0RG_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_07 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE0LD_1LF1RE_1RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE0RD_1RF1LE_1LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_08 : ~halts (TM_from_str "1RB---_0LC1RG_1RD1LC_1RB1LE_0RA1LF_0LE0LD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LD1RC_1LB1RE_0LA1RF_0RE0RD_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_1LD0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_1RD0LA_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_536_10 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1RE1RG_1LF1RB_1RA0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD0RE_1LE1LG_1RF1LB_1LA0RF_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_11 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LD0LE_0LA1RF_1RF0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RD0RE_0RA1LF_1LF0RG_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_12 : ~halts (TM_from_str "1RB---_0RC0LD_0RD1RC_0LE0LA_1LF0LG_1LB0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD1LC_0RE0RA_1RF0RG_1RB0RF_1RB1LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_13 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RA_1LE1RG_1RF0LB_1RC1LD_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LA_1RE1LG_1LF0RB_1LC1RD_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_14 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RB_1LE1LC_1LA1LD_1LD1RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD0LB_1RE1RC_1RA1RD_1RD1LG_0LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_15 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1RE0RA_1RF0LF_0LG1LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1LE0LA_1LF0RF_0RG1RE_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_16 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LD_1RE0RG_1LF0RD_1LB0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RD_1LE0LG_1RF0LD_1RB0RE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_536_17 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RE_1LE1LA_1RC1RF_1LG0LC_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LE_1RE1RA_1LC1LF_1RG0RC_1RD1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_18 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LF_1RE0LA_1LF0RG_1LC0LE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RF_1LE0RA_1RF0LG_1RC0RE_1LF1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_19 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RA_0LE1LB_0RG0LF_0LD1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LA_0RE1RB_0LG0RF_0RD1RG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_20 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RA_1LE0LD_0RG0LF_1LD0RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LA_1RE0RD_0LG0RF_1RD0LF_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_21 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LF_0LE1LB_1LB0RC_1RG0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RF_0RE1RB_1RB0LC_1LG0RC_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_22 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_0LE0LG_1RA1LF_1RC0LD_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_0RE0RG_1LA1RF_1LC0RD_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_23 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1LE1LF_1RC0LD_1RG0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1RE1RF_1LC0RD_1LG0RG_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_536_24 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LC_0RE1LF_1LA1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1RC_0LE1RF_1RA1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
