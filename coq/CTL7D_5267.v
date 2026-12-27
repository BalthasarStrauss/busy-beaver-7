(* CTL7D_5267.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5267) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5267_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE1LD_0RE0LC_1RB1LF_0LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RE1RD_0LE0RC_1LB1RF_0RG---_0RC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_01 : ~halts (TM_from_str "1RB0RD_1LC0RD_---1LD_1LE0RE_1LF1LG_0LG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_---1RD_1RE0LE_1RF1RG_0RG1LG_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_02 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0RE1RG_1RF0LB_1RC1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_0LE1LG_1LF0RB_1LC1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_03 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_0RA1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_0LA1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LB_---0RE_1RG0LF_1RG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RB_---0LE_1LG0RF_1LG1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA1LB_---0RE_1RF0LE_1RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA1RB_---0LE_1LF0RE_1LA0RC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD---_1LF1LE_1LA0LB_1RG0LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD---_1RF1RE_1RA0RB_1LG0RD_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD0LC_1RE1LD_1RF0LC_1LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RD0RC_1LE1RD_1LF0RC_1RG---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_08 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1RD_1RG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1LD_1LG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RB1LD_1LC0LG_0RF1LE_1LB1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1LB1RD_1RC0RG_0LF1RE_1RB1RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0LF_0LE0RA_1LC1LB_0LG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD0RF_0RE0LA_1RC1RB_0RG---_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1LF_1LE0LG_1RB0RC_1LD---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1RF_1RE0RG_1LB0LC_1RD---_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1LF_1LE0LG_1RB0RC_1LD---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1RF_1RE0RG_1LB0LC_1RD---_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_13 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0LD_0LE0RG_0RF1LB_0LB1RD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE0RD_0RE0LG_0LF1RB_0RB1LD_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_14 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RF1RD_1RE1LB_1RA0RG_---0RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LF1LD_1LE1RB_1LA0LG_---0LD_0RA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_15 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_16 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_17 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB0LA_1RF0RG_0LF0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB0RA_1LF0LG_0RF0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_18 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_1RF0RF_0LF0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_1LF0LF_0RF0LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_19 : ~halts (TM_from_str "1RB0RE_1LC1LC_1RA0LD_1LB1RB_---1RF_0RG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1LA0RD_1RB1LB_---1LF_0LG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_20 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0RB_1LD1RA_1LF---_0LA1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD0LB_1RD1LA_1RF---_0RA1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_21 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_22 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD0LD_1LE1LD_1RA1LC_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1LD0RD_1RE1RD_1LA1RC_1LA0LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5267_23 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LE1LE_0LF1LE_0RG0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RE1RE_0RF1RE_0LG0RE_1LC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5267_24 : ~halts (TM_from_str "1RB0RF_0RC1LF_0RD---_1RE0LA_0RF0RF_1LA0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_0LD---_1LE0RA_0LF0LF_1RA0RG_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
