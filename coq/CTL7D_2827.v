(* CTL7D_2827.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2827) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1LA0LE_1LF0LD_0LD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1RA0RE_1RF0RD_0RD0RF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_01 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RB_1LF1LC_1RA1LF_0LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LB_1RF1RC_1LA1RF_0RG---_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_02 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RB_1LE0LE_1LF0LD_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1LB_1RE0RE_1RF0RD_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1LE1RD_0RC0LF_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RF_1RE1LD_0LC0RF_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC0RB_0LB0LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC0LB_0RB0RB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_05 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1LF_1RA0LE_1LD0LD_0RE1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1RF_1LA0RE_1RD0RD_0LE1LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LF_1RG0RE_---1RF_1LC0LC_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RF_1LG0LE_---1LF_1RC0RC_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2827_07 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RE1RD_1LB---_0RF0LB_1RG0RC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LE1LD_1RB---_0LF0RB_1LG0LC_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_08 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_0LE0LG_1RF0RD_1RA1RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1RD_0RE0RG_1LF0LD_1LA1LE_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_09 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_0RE1RG_1LF1LA_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_0LE1LG_1RF1RA_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_10 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD---_1LE1LD_0RA0LF_0RG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD---_1RE1RD_0LA0RF_0LG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_11 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_1LE0LE_0LF0LD_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LG_1RE0RE_0RF0RD_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_12 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0RA_1LE0LE_1LF0LD_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0LA_1RE0RE_1RF0RD_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_13 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RE_1LE---_1LF0RA_0LF1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LE_1RE---_1RF0LA_0RF1RG_1LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_14 : ~halts (TM_from_str "1RB1LA_0RC1LC_0RD0RF_1LD1LE_0LA1LG_0RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_0LD0LF_1RD1RE_0RA1RG_0LC0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0RG_0LF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0LG_0RF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1LD_1LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1RD_1RB0RF_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_17 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LF0LD_0LE1RF_1LA0LG_0LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RF0RD_0RE1LF_1RA0RG_0RC1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA0LD_1LE---_1LF1LB_0LC1LE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA0RD_1RE---_1RF1RB_0RC1RE_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_19 : ~halts (TM_from_str "1RB1LA_1LC1LC_1RA0LD_1RE0LE_0RF0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_1LA0RD_1LE0RE_0LF0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_20 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LD0LC_1RE0LA_1RF---_1RD1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LC_0RD0RC_1LE0RA_1LF---_1LD1LG_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_21 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1RA_1RE1RF_1LA1RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1LA_1LE1LF_1RA1LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_22 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD1RG_0LE0LD_1RF1RC_1LA---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD1LG_0RE0RD_1LF1LC_1RA---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_23 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD---_1RE1RD_1LB0RD_0LA0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD---_1LE1LD_1RB0LD_0RA0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2827_24 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD0LC_1RE0LC_0RA0RF_0LG---_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1RD0RC_1LE0RC_0LA0LF_0RG---_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
