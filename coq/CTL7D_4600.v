(* CTL7D_4600.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4600) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LB1RD_0RE1LE_1RF0LG_1RC1RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RB1LD_0LE1RE_1LF0RG_1LC1LA_1LE0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC0LE_1RF1RG_1LG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC0RE_1LF1LG_1RG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LB0LD_1RE1RF_1RD0RA_1RB0RC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RB0RD_1LE1LF_1LD0LA_1LB0LC_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE0RD_1LF0LD_0LA1LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE0LD_1RF0RD_0RA1RE_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1LF1LE_0RC0LD_1LA0LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1RF1RE_0LC0RD_1RA0RB_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_05 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RA1LE_0RC0LB_1RG0LD_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LF_0LA1RE_0LC0RB_1LG0RD_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_06 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LE_1LB0RF_0RB1LC_1RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD1RE_1RB0LF_0LB1RC_1LA1LG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_07 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RE0LD_1LF0RC_0LC0LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LE_1LE0RD_1RF0LC_0RC0RG_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB---_1RD1RE_1LF0LB_1LG0LF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB---_1LD1LE_1RF0RB_1RG0RF_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1RD_1LA1LD_---1RF_1RG0LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1LD_1RA1RD_---1LF_1LG0RA_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_0LE1LF_1LA---_0RB1LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_0RE1RF_1RA---_0LB1RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RA0RD_1LE1RD_1LA1LF_1RG0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LA0LD_1RE1LD_1RA1RF_1LG0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RD1LC_1RE1RA_1LF1RG_1LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LD1RC_1LE1LA_1RF1LG_1RD1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4600_13 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA1LF_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA1RF_0RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1LE_1LE0LB_0RF0LA_1RC1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1RE_1RE0RB_0LF0RA_1LC1LE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_15 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RG1LA_0RE1LC_1RF---_1RC0RA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_0LG1RA_0LE1RC_1LF---_1LC0LA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF1LA_1RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF1RA_1LG1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF1LA_1RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF1RA_1LG1LD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_0LC1LE_0RB1LE_1LD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LF_0RC1RE_0LB1RE_1RD0LG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1LF_1LE1RD_---0RB_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA1RF_1RE1LD_---0LB_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_20 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1RE1LF_0RB1LE_0RG0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1RD_1LE1RF_0LB1RE_0LG0LF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_21 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LE1RD_0RF1RC_1LA0LA_1RG1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RE1LD_0LF1LC_1RA0RA_1LG1LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_22 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA0RD_1LA1RD_0RB0LF_1RF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA0LD_1RA1LD_0LB0RF_1LF0LC_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_23 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LG1LD_1RE1LA_0RB1RA_1LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RG1RD_1LE1RA_0LB1LA_1RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4600_24 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_0RE1LG_0RA0LE_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_0LE1RG_0LA0RE_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
