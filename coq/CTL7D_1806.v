(* CTL7D_1806.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1806) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_0LE---_1LG0LF_1RE1RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0RG_0RE---_1RG0RF_1LE1LB_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LD_1LA1LC_1RF0RA_1RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RD_1RA1RC_1LF0LA_1LG1LE_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_02 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LC_0LE0RA_1RE0RB_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RC_0RE0LA_1LE0LB_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1RE0LA_0RF1RB_1RG1RF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_1LE0RA_0LF1LB_1LG1LF_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_0RE0RA_1LF1RF_1LC1RD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RG_0LE0LA_1RF1LF_1RC1LD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_05 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LD0LD_1RE0LC_0RG0RF_1RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1RD0RD_1LE0RC_0LG0LF_1LE0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1806_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LE_0RF1RE_1RD1RG_1RB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RE_0LF1LE_1LD1LG_1LB0RE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_07 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1LE1LG_0RF1LB_0RA1RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD---_1RE1RG_0LF1RB_0LA1LG_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF0RD_0RC1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB1LG_1LF0LD_0LC1LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB1RG_1RC1RF_0LD0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB1LG_1LC1LF_0RD0LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE0LG_1LA1RD_1RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE0RG_1RA1LD_1LD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_11 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD0RF_1LE1LC_0LB0LG_0RC0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1RD0LF_1RE1RC_0RB0RG_0LC0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB1LC_0RF0LF_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB1RC_0LF0RF_1LG0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_0LD1RA_0RF1RG_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_0RD1LA_0LF1LG_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RA0LD_0RC1LE_0LF1LG_0RD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LA0RD_0LC1RE_0RF1RG_0LD0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_15 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF0LD_1LE1LA_0RF---_1RG0RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RF0RD_1RE1RA_0LF---_1LG0LB_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_0LG0RE_1RF---_1RG1RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_0RG0LE_1LF---_1LG1LC_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_17 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA1RF_---1RG_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD1LA_0RE1RA_0RF0LB_0RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD1RA_0LE1LA_0LF0RB_0LG0RB_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_19 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE1LA_1RC1RA_1RF1RG_0LA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LE1RA_1LC1LA_1LF1LG_0RA1LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1LD_1LA1LG_1RA0RF_0RA1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1RD_1RA1RG_1LA0LF_0LA1LA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RF0LD_0LE0RD_1LA0RA_1RG---_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LF0RD_0RE0LD_1RA0LA_1LG---_0RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_1LA0LE_---1RD_1LG0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_1RA0RE_---1LD_1RG0LB_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_1LG0RE_1RF1LE_1RG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_1RG0LE_1LF1RE_1LG0LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1806_24 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_0LC0RE_0LC1RF_1RG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_0RC0LE_0RC1LF_1LG0LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
