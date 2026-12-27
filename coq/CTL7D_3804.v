(* CTL7D_3804.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3804) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_1RB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_1LB0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RD1LD_1RE0LC_1RF0LD_0LB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LD1RD_1LE0RC_1LF0RD_0RB0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0LA1RF_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0RA1LF_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3804_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RE1LE_---0RF_0RG0LB_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LE1RE_---0LF_0LG0RB_1RG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3804_04 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_1RA0RE_1LF0LC_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RE1RD_1LA0LE_1RF0RC_0LA0RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_05 : ~halts (TM_from_str "1RB1RD_1LC1RC_0LD0LB_1RE0RG_0RF---_1RG0LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_0RD0RB_1LE0LG_0LF---_1LG0RD_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_06 : ~halts (TM_from_str "1RB1RD_1RC---_1LA1LE_1RE0LE_1RF0LD_1RG0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RA1RE_1LE0RE_1LF0RD_1LG0LA_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_07 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RG1LC_0LA0LC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LG1RC_0RA0RC_1LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_08 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LA0RD_1LG1LE_1RC1LF_---0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RA0LD_1RG1RE_1LC1RF_---0RD_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_09 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD1RA_1RE0LD_1RF---_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_1RD1LA_1LE0RD_1LF---_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LD0RE_0LE1LD_0RF1LB_0LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RD0LE_0RE1RD_0LF1RB_0RA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_11 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1LG1RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1RG1LF_0LD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_12 : ~halts (TM_from_str "1RB1RE_0LC1LA_1LD1LB_1RA0RG_0RF1RD_---1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RA_1RD1RB_1LA0LG_0LF1LD_---1LA_1RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_13 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0LF_1LE1RA_1LF1RD_0LG0LC_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD0RF_1RE1LA_1RF1LD_0RG0RC_1LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_14 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RA_0LA0LE_1LD0LF_1RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RD1LA_0RA0RE_1RD0RF_1LA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3804_15 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1RB_1LA0RG_1LF0LA_1LA1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD1LB_1RA0LG_1RF0RA_1RA1RD_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_16 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD1RB_1LE1LD_1RD1LF_0LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD1LB_1RE1RD_1LD1RF_0RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_17 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RC_0LE0LA_1LB0LE_1LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LC_0RE0RA_1RB0RE_1RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_18 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1LE_0LE1LF_0RA0LC_1LG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1RE_0RE1RF_0LA0RC_1RG1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_19 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_1RA0RG_1RF0LE_1LG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_1LA0LG_1LF0RE_1RG---_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_20 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LE_1LC0RE_1LC0LF_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RE_1RC0LE_1RC0RF_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_21 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_0RE0LG_1LF1RD_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_0LE0RG_1RF1LD_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3804_22 : ~halts (TM_from_str "1RB1RE_1LB1LC_0LD1LF_1RE1LC_0RA1RA_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_0RD1RF_1LE1RC_0LA1LA_1RG0RB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_23 : ~halts (TM_from_str "1RB1RE_1LB1RC_0LE0RD_0LC1RG_0LF1LC_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_0RE0LD_0RC1LG_0RF1RC_1LG1RD_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3804_24 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA1LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
