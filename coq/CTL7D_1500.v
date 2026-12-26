(* CTL7D_1500.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1500) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_00 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1RA_1LE0LC_1LF0LD_1RG0LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD1LA_1RE0RC_1RF0RD_1LG0RE_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LE0LG_0RF0LF_0LG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1RE0RG_0LF0RF_0RG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_02 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LB_1LD1RE_1LF0RD_1RA0LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RB_1RD1LE_1RF0LD_1LA0RF_1RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_03 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RE_1LD1RB_1LA0LF_1LG1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LE_1RD1LB_1RA0RF_1RG1RG_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RA1RD_0RE1LG_0RF0LA_1LB1RF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LA1LD_0LE1RG_0LF0RA_1RB1LF_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LC_0LF0LG_0RA0LF_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RC_0RF0RG_0LA0RF_0RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE1LA_0RB1LF_1LB1RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1LE1RA_0LB1RF_1RB1LF_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_07 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1LC_0RE0LC_0RG1RF_1RE0LB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD1RC_0LE0RC_0LG1LF_1LE0RB_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_08 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0RB0LC_0RB1RF_0RG0RC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0LB0RC_0LB1LF_0LG0LC_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_0RC0LF_1RA1RE_0LG1LB_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_0LC0RF_1LA1LE_0RG1RB_1LG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_0RC0RE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_0LC0LE_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_11 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RG_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_0LE1LF_1RF1RA_1RE0RB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_0RE1RF_1LF1LA_1LE0LB_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_13 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LF_1RE1LE_0RF0LB_1RA1RE_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0RF_1LE1RE_0LF0RB_1LA1LE_0RE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_1RB0LE_0LC1RE_0RA1RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_1LB0RE_0RC1LE_0LA1LG_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_15 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1RC_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD1LC_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_16 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LF_1RE0RA_1LF1RC_0LC0LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0RF_1LE0LA_1RF1LC_0RC0RE_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_17 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_1RF0LE_1RD0LD_0RC0LB_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_1LF0RE_1LD0RD_0LC0RB_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1500_18 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RD1LD_1LE1RF_1LC1LG_1LA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_0LD1RD_1RE1LF_1RC1RG_1RA0LB_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_19 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1LD_0RB0RF_1RD0RC_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA1RD_0LB0LF_1LD0LC_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_20 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LD_0RE0LG_1LF1RA_1LG0LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0RD_0LE0RG_1RF1LA_1RG0RD_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_21 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RG_0RE1RE_1LF1RC_1LA0LE_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LG_0LE1LE_1RF1LC_1RA0RE_0RF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_22 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LC1RD_1RF0LE_0LA1LD_---1RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RC1LD_1LF0RE_0RA1RD_---1LG_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_23 : ~halts (TM_from_str "1RB0LA_0RC0RF_0RD0RA_1RE1LG_1RF---_1LD1RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0LD0LA_1LE1RG_1LF---_1RD1LF_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1500_24 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LF_0LE0RB_0LA1LD_1LE1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0RF_0RE0LB_0RA1RD_1RE1LC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
