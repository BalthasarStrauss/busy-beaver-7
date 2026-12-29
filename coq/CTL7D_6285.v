(* CTL7D_6285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_00 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_0RB0LE_1LF1LA_1RB0LG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1RD1LD_0LB0RE_1RF1RA_1LB0RG_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_0RE1RB_1LF0LE_1LC0LA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LG_0LE1LB_1RF0RE_1RC0RA_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_1RE0LE_0RC1LB_1RC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LF_1LE0RE_0LC1RB_1LC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_0RE1RD_1LF1LE_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_0LE1LD_1RF1RE_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LE_1LE---_1LB0LF_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RE_1RE---_1RB0RF_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RD_1RC1LE_0LF0RC_0LG0LA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RB1LD_1LC1RE_0RF0LC_0RG0RA_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LF_0LD1RA_1LG1RC_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RF_0RD1LA_1RG1LC_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_07 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LB_1RE0RC_1LF1RF_0RG0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RB_1LE0LC_1RF1LF_0LG0RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_0LE1LA_1LF0LE_0LG1LD_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_0RE1RA_1RF0RE_0RG1RD_0LG0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_09 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1LA_0LE0RA_1LF1RG_0LB0LE_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD1RA_0RE0LA_1RF1LG_0RB0RE_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_10 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0RG_0LE0LA_0LF0RA_1LD0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0LG_0RE0RA_0RF0LA_1RD0LG_1RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6285_11 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_1LC0RA_1RE0LF_0LC1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LE0RD_1RC0LA_1LE0RF_0RC1LG_1LF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB0LD_1RF0RA_0RG0LC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE1RD_0RB0RD_1LF0LA_0LG0RC_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_0LE1RA_1LF0RF_0LC0LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_0RE1LA_1RF0LF_0RC0RE_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6285_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE1RA_0RC0LB_1LE0RD_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE1LA_0LC0RB_1RE0LD_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LA1LD_0RB0LE_1RF1LG_0RD1LD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RA1RD_0LB0RE_1LF1RG_0LD1RD_0LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_16 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_17 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LF1LD_1RE0LA_1LD0RC_0RD---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0RF1RD_1LE0RA_1RD0LC_0LD---_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6285_18 : ~halts (TM_from_str "1RB0LC_0LC0LC_---0RD_1LE1LB_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RC_---0LD_1RE1RB_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_20 : ~halts (TM_from_str "1RB0LC_1LC0LF_0RD1RD_1RA1LE_---1LF_1RG1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_0LD1LD_1LA1RE_---1RF_1LG1RG_0LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RE1LD_1LE1LA_0LF0RB_1LG0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LE1RD_1RE1RA_0RF0LB_1RG0LC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD1LD_1LE0RB_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD1RD_1RE0LB_1LB0RF_1RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6285_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_0LE0RG_1RA1LB_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE1RD_0RE0LG_1LA1RB_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
