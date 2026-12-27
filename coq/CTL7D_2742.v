(* CTL7D_2742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_00 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_0RG0LF_1RC1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_0LG0RF_1LC1LB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_01 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RB0LD_0RB1LF_1RA0LF_0LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LB0RD_0LB1RF_1LA0RF_0RE0RG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_1RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_1LG---_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RF_1LA0LA_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LF_1RA0RA_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1LC_---1RA_0LF1LE_1RG0LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1RC_---1LA_0RF1RE_1LG0RF_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2742_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RG1LA_0RF0RE_0RF0LC_1LB---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LG1RA_0LF0LE_0LF0RC_1RB---_1LD0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0RC_1RE0RA_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0LC_1LE0LA_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_08 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RF_1LE1LG_1LF0LF_1RG0LA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LF_1RE1RG_1RF0RF_1LG0RA_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_1LG1RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_1RG1LG_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_10 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_11 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RG_1LF0LA_1RF0LA_1RB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD0LG_1RF0RA_1LF0RA_1LB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_0LE1RE_1LA0LF_0LB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LG_0RE1LE_1RA0RF_0RB1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_1RF0LA_1LA0LA_0RG1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_1LF0RA_1RA0RA_0LG1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1LD1RE_1LF0LG_1LA1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0RD0LA_1RD1LE_1RF0RG_1RA1RC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LE_---1LC_0LF1LA_1LB0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1RE_---1RC_0RF1RA_1RB0LA_0LC0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_16 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0RG_1LD1LE_1LA1RF_0RD0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0RD0LG_1RD1RE_1RA1LF_0LD0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_17 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RA_0LF0LA_0RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LA_0RF0RA_0LA0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_19 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1RE0RB_1RF0LG_1LG1RA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD---_1LE0LB_1LF0RG_1RG1LA_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_20 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0LA_1RF1LC_0RC0LD_0RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0RA_1LF1RC_0LC0RD_0LG1LB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RG1LE_1LA0LE_0RE0RD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LG1RE_1RA0RE_0LE0LD_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2742_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RA_1RA1LE_1RG0LD_1LA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LA_1LA1RE_1LG0RD_1RA0RC_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2742_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LE0LF_1LA1LD_0LC0LA_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RE0RF_1RA1RD_0RC0RA_1RA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2742_24 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RE1LA_0RB1RF_1LB---_1RB1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LE1RA_0LB1LF_1RB---_1LB1RG_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
