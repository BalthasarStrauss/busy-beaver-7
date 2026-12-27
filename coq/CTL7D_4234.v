(* CTL7D_4234.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4234) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LG_0RF0LE_0LC0LC_1RE1RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RG_0LF0RE_0RC0RC_1LE1LA_1RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LF0LE_1RF0LD_1RB0LC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RF0RE_1LF0RD_1LB0RC_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LD_1LE1RA_1LF0LE_1LB1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RD_1RE1LA_1RF0RE_1RB1RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0LF0LE_0LC0RE_1LB0LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_0RF0RE_0RC0LE_1RB0RA_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_05 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1RE0LB_1LF0RC_1LG1LE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1LE0RB_1RF0LC_1RG1RE_1RC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_06 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_07 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LB_1LB0RE_0LC1RF_0RG1RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RB_1RB0LE_0RC1LF_0LG1LD_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4234_08 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RE_0LB0RA_0RF1LF_0LC1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LE_0RB0LA_0LF1RF_0RC1LG_1LC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_0LE1RE_1LB1RA_0LC0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_0RE1LE_1RB1LA_0RC0RF_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_10 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LF_1RE0RA_1LF1RC_0LC0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RF_1LE0LA_1RF1LC_0RC0RE_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_1LG0LE_0LC1LF_0LD0RB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_1RG0RE_0RC1RF_0RD0LB_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_12 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RD_1LE0RG_1LF0LG_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LD_1RE0LG_1RF0RG_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RC0LD_0LB0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LC0RD_0RB0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RA_1LA0LE_1LD0LF_1LE1LE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LA_1RA0RE_1RD0RF_1RE1RE_0LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_16 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0LE_1LF0RA_1RC0LC_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0RE_1RF0LA_1LC0RC_0LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4234_17 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1LD_1RE0RG_1LA0RF_1RC---_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LA_1LD1RD_1LE0LG_1RA0LF_1LC---_0RG0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_18 : ~halts (TM_from_str "1RB0LA_0RC---_1RD---_1LE0RG_0LA1LF_0LE0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD---_1RE0LG_0RA1RF_0RE0RD_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_19 : ~halts (TM_from_str "1RB0LA_0RC0RA_0LD1RD_1LE0RG_0RF0LC_---1LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_0RD1LD_1RE0LG_0LF0RC_---1RA_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_20 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RA_1LE1LG_1LB1LD_---1RC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LA_1RE1RG_1RB1RD_---1LC_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_21 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RA_1LE1LG_0LF1LD_1LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0LA_1RE1RG_0RF1RD_1RA1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_22 : ~halts (TM_from_str "1RB0LA_0RC1LB_0LD1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_0RD1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_23 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RE_1LA1RG_1LB0RF_1RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_0RD1LE_1RA1LG_1RB0LF_1LC0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4234_24 : ~halts (TM_from_str "1RB0LA_1LC---_0RD1RC_1RE1LF_1LD1RA_1LG1LD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LD1LC_1LE1RF_1RD1LA_1RG1RD_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
