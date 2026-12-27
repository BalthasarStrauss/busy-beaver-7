(* CTL7D_3028.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1RA0LF_0RC0RC_1RD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RF0RD_1LA0RF_0LC0LC_1LD0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0LD_0RA1RC_---1LF_1LG1LD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RE0RD_0LA1LC_---1RF_1RG1RD_0LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LE0LF_0LB1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RE0RF_0RB1LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD1LB_0LE0LD_1RE0RB_0RA0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD1RB_0RE0RD_1LE0LB_0LA0LB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1LB_1LE0LC_1RF---_1LF0RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1RB_1RE0RC_1LF---_1RF0LA_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_06 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_0LA0LE_0LF0LE_1LC1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_0RA0RE_0RF0RE_1RC1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_07 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_---1LB_1RF1RE_1LG1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RE_---1RB_1LF1LE_1RG1LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3028_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LB_0RC1RB_0RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RB_0LC1LB_0LA0RF_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RA_0LE0RB_1LB1LF_0LB1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LA_0RE0LB_1RB1RF_0RB1RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0RE1RB_1LF1LF_1LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_0LE1LB_1RF1RF_1RB0RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_0RD0LD_0LE0RD_1LF---_1LE1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0LD0RD_0RE0LD_1RF---_1RE1RG_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LF_1LA1RE_1LC1RF_0LC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1RF_1RA1LE_1RC1LF_0RC0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_13 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RA_---1LE_0LG0LF_1RE0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD0LA_---1RE_0RG0RF_1LE0RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD---_1RA0LE_1LD1LF_1LD0LB_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD---_1LA0RE_1RD1RF_1RD0RB_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_15 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD1RB_1RE0LG_0RF1RB_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD1LB_1LE0RG_0LF1LB_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3028_16 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_1RE0LA_1LF0RA_1LC0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD0RF_1LE0RA_1RF0LA_1RC0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
