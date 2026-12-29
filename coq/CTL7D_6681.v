(* CTL7D_6681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_0RG0RA_0RB0RE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_0LG0LA_0LB0LE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_01 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE1LF_1RD0LD_1RC0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE1RF_1LD0RD_1LC0LG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0RE0RB_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0LE0LB_1RF0RE_0LG0RE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_03 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RF_1LE0LG_0LA1RB_1RC1RF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LF_1RE0RG_0RA1LB_1LC1LF_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_04 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RC_1RE0RA_1LF0LF_1RD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LC_1LE0LA_1RF0RF_1LD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_05 : ~halts (TM_from_str "1RB---_1LC0LG_0RD1LB_0RF1RE_1RF1RD_1RB0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LD1RB_0LF1LE_1LF1LD_1LB0RC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RD_1RG1LE_1RC1LF_0LE1RD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LD_1LG1RE_1LC1RF_0RE1LD_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_0RE1RG_0RF0RA_0LG1RE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_0LE1LG_0LF0LA_0RG1LE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF0LE_0LF0RE_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF0RE_0RF0LE_1RG0LA_1RB0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RE1LC_1LB0RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LE1RC_1RB0LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_10 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_1RB1LC_1LB0RE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_1LB1RC_1RB0LE_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_0RC1LF_0LE0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_0LC1RF_0RE0RC_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RE1LC_1LB0RA_0RG0LD_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LE1RC_1RB0LA_0LG0RD_1RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_1LB0LC_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_1RB0RC_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_14 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_0LF0RC_1LF0RA_1LB0RG_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_0RF0LC_1RF0LA_1RB0LG_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_15 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LB_1RE0RG_0RF1RA_1RG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_0RD1RB_1LE0LG_0LF1LA_1LG---_1RB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_16 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE1LD_1LE1LG_1LC1LA_0RA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LE1RD_1RE1RG_1RC1RA_0LA1RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_17 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RC_1LE0RG_1RF0LC_0RA0LF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LC_1RE0LG_1LF0RC_0LA0RF_0RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_0LE0RE_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LE_0RE0LE_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6681_19 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LD_0LE0RE_1LF1LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RD_0RE0LE_1RF1RB_0LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_20 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LC0RD_1RC1RE_1LE1LA_---1LG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1RC0LD_1LC1LE_1RE1RA_---1RG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_21 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE0LB_1RF---_1RG0RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE0RB_1LF---_1LG0LA_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_22 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE0RB_1RF---_1RG0RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE0LB_1LF---_1LG0LA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_23 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_1LE0RB_0LB0LF_0RD1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LD0RC_1RE0LB_0RB0RF_0LD1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6681_24 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LD_0RE0RG_1LF1RF_1LA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RD_0LE0LG_1RF1LF_1RA---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
