(* CTL7D_4155.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4155) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LB_1RE1RG_1LC1RB_0RB0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RB_1LE1LG_1RC1LB_0LB0RC_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LE1RD_1RF0RC_1RF1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RE1LD_1LF0LC_1LF1RB_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RA_1RE0LD_1LF0RC_0LG0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LA_1LE0RD_1RF0LC_0RG0RG_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1RF0LE_1RD0LD_0RC1LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1LF0RE_1LD0RD_0LC1RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LC_1RE0LC_1RF0RA_1RB0RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RC_1LE0RC_1LF0LA_1LB0LG_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_05 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1LE0LE_1RF0LD_0RC0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_1RE0RE_1LF0RD_0LC0LD_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4155_06 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_0LE0RG_0RF0LF_1LE1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_0RE0LG_0LF0RF_1RE1RB_1RF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LE0LD_0LF1LE_1RA0LG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1RE0RD_0RF1RE_1LA0RG_1LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_1RE0RF_1RF1LG_0LE0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RG_1LE0LF_1LF1RG_0RE0LA_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_1LE1LB_1LF0LE_0LG0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_1RE1RB_1RF0RE_0RG0LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LD_1LE0RB_0LB0LG_0RF1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RD_1RE0LB_0RB0RG_0LF1RG_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_11 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_0LF0LE_1LD0LD_1RF0RB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LG_0RF0RE_1RD0RD_1LF0LB_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_12 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_13 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RD_0LE0RE_1RA1LF_1LD0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LD_0RE0LE_1LA1RF_1RD0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_14 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_1RA0LE_1RB1LF_0LB0LD_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_1LA0RE_1LB1RF_0RB0RD_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_15 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RB0LC_0LC0RA_1RG0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LB0RC_0RC0LA_1LG0LF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_17 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RB_1LD0LE_1LC0LF_1RA1LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LB_1RD0RE_1RC0RF_1LA1RG_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_18 : ~halts (TM_from_str "1RB0LA_0LC---_1LF1RD_0RE1RE_1RC1RG_1LA1LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RF1LD_0LE1LE_1LC1LG_1RA1RF_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_19 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LA0RB_1RE1RF_1LF1LC_1RG0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RA0LB_1LE1LF_1RF1RC_1LG0RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_20 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1LD_1LC1LA_---0RA_0RA0RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1LE1RD_1RC1RA_---0LA_0LA0LG_0LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_21 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RE_0LC1RF_0RF0LE_1LG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LE_0RC1LF_0LF0RE_1RG1LC_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4155_22 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RC_1LA1LE_---1LF_0LA1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RB_1RD1LC_1RA1RE_---1RF_0RA1LG_1LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_23 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1LE0LE_1RF0LD_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1RE0RE_1LF0RD_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4155_24 : ~halts (TM_from_str "1RB0LA_0RC1LC_0LC1RD_0RE0RA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_0RC1LD_0LE0LA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
