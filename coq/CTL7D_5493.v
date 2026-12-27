(* CTL7D_5493.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5493) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RA1LD_1RB0LA_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LA1RD_1LB0RA_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB1LA_0LC1RB_0RF0LD_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LB1RA_0RC1LB_0LF0RD_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF1RD_1RC0LA_1LB1LA_0RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RF1LD_1LC0RA_1RB1RA_0LA1RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD1RF_1RG0LA_1LB1LA_---0RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0RD1LF_1LG0RA_1RB1RA_---0LD_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5493_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RE_1LA0LD_0RD1RD_0RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LE_1RA0RD_0LD1LD_0LG---_0RB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5493_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_1LA0RC_1RG0LB_0LA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD1LF_1RA0LC_1LG0RB_0RA0LE_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_06 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD1LC_1LA1RF_0LG0LA_1RB0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD1RC_1RA1LF_0RG0RA_1LB0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_0LE0LF_0RB1LD_0RF1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD---_0RE0RF_0LB1RD_0LF1RA_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_08 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_1LB0LC_1RC1LG_0LE0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LE_1RB0RC_1LC1RG_0RE0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_1LE0RF_1LD0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_1RE0LF_1RD0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_10 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD---_1LE1LD_0RD0RA_1LG0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD---_1RE1RD_0LD0LA_1RG0LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD0LA_1LA1RD_1LC0LC_0LG1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD0RA_1RA1LD_1RC0RC_0RG1RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_12 : ~halts (TM_from_str "1RB1LF_1LC---_0RG1LD_0RE1LG_0RF1RE_1LB0LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LG1RD_0LE1RG_0LF1LE_1RB0RD_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_13 : ~halts (TM_from_str "1RB1LF_1LC0LA_---0LD_1RE1RB_1LA0RG_0RE0LB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_---0RD_1LE1LB_1RA0LG_0LE0RB_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RD0LD_1LE0RE_1LA0LG_1RB---_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LD0RD_1RE0LE_1RA0RG_1LB---_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_16 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RC0RD_1LE1RD_1LA0LF_1LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1LC0LD_1RE1LD_1RA0RF_1RC0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA0RF_1LB0LA_0RC1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_18 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0RC_1RE0LA_1LA1RC_1LB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0LC_1LE0RA_1RA1LC_1RB0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_19 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0RE_---0LC_1LA1RC_0RG1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0LE_---0RC_1RA1LC_0LG1RC_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_20 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RE1LD_1LC0LA_1RB0RF_1RE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_0LE1RD_1RC0RA_1LB0LF_1LE0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_21 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD---_1LE1RE_1RA1LF_1LA0LA_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD---_1RE1LE_1LA1RF_1RA0RA_0LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_22 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LB_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_23 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_1RA0LE_0RE0LF_0RB---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1LC_1LA0RE_0LE0RF_0LB---_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5493_24 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RD1LB_0LE1RD_1LA1RF_0RC0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_0LD1RB_0RE1LD_1RA1LF_0LC0LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
