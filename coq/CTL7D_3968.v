(* CTL7D_3968.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3968) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LE1LD_1RB0LF_0RG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD---_1RE1RD_1LB0RF_0LG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_01 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RG_1LA0LF_0LF1LD_0RA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LG_1RA0RF_0RF1RD_0LA1RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_0LA1LA_1LC1LD_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LF_0RA1RA_1RC1RD_0LG0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RE_1LA0LC_0RD0LG_0RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LE_1RA0RC_0LD0RG_0LA1LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RB_1LA---_0LA0LG_0LG0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LB_1RA---_0RA0RG_0RG0RA_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_1LE0LF_1RB0RD_1LC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LB_1RE0RF_1LB0LD_1RC---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1RE0LC_1LF1RB_0LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_1LE0RC_1RF1LB_0RC1RF_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RB_1LA0LA_0LA1LF_0LG0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LB_1RA0RA_0RA1RF_0RG0RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RA_0LA---_0LF0LC_1LG0LC_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LA_0RA---_0RF0RC_1RG0RC_0LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_1LA0LG_0LF0LD_1LC1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_1RA0RG_0RF0RD_1RC1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RE_0RA0LF_1LF0LG_0LA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LE_0LA0RF_1RF0RG_0RA1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RE_1LA1LF_1LA0LD_---1LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LE_1RA1RF_1RA0RD_---1RG_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RF_1RE1RA_0LF0RG_1LC0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0LF_1LE1LA_0RF0LG_1RC0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1LC_1LA0LD_0RC0LG_0RB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD1RC_1RA0RD_0LC0RG_0LB1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LA_1LE0RA_1LA0LD_0RG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RA_1RE0LA_1RA0RD_0LG0RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_0LD0RA_1LC0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_0RD0LA_1RC0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_16 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_1LE1RB_1RD0LA_0LE0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_1RE1LB_1LD0RA_0RE0LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3968_17 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LD1RD_1LA0RD_0LA1LF_0LG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0RD1LD_1RA0LD_0RA1RF_0RG---_0LD0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_18 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LA0RD_1LC1RB_0LA1LF_1LG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1RA0LD_1RC1LB_0RA1RF_1RG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_19 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB0RG_---0LF_1RG0LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB0LG_---0RF_1LG0RA_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1RD_1RG1LB_0LF0RF_1RD0LD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_---1LD_1LG1RB_0RF0LF_1LD0RD_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_21 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_1RG1LA_1RF0LD_0LE0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_1LG1RA_1LF0RD_0RE0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_22 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA0LD_1RA0LA_1LF1LA_0RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA0RD_1LA0RA_1RF1RA_0LC0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1RE0LF_1RG1RB_1LB1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1LE0RF_1LG1LB_1RB1LD_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3968_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD1LB_0LE1LG_1RE0RA_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD1RB_0RE1RG_1LE0LA_0LA0RB_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
