(* CTL7D_4051.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4051) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LD0LC_0RE1LF_1LA1RE_1LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RD0RC_0LE1RF_1RA1LE_1RG0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4051_01 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RF0RA_1RE1LA_---1RC_0LD0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1LF0LA_1LE1RA_---1LC_0RD0RF_1LA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_---0RA_0LE0RE_1RF0LF_1RG0LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_---0LA_0RE0LE_1LF0RF_1LG0RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA0RA_1LA0LF_0RG1RF_1RB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RA0LA_1RA0RF_0LG1LF_1LB0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LF0LD_1RE0LE_0RB0LG_0RA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RF0RD_1LE0RE_0LB0RG_0LA0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RE0LD_1LA0LA_0RF1RC_0RG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LE0RD_1RA0RA_0LF1LC_0LG1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1LA0LE_1LD0RA_0RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1LC_1RA0RE_1RD0LA_0LG0RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_07 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RD_0LA0LE_0RB1LF_1LE0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LD_0RA0RE_0LB1RF_1RE0RG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RF_0RG1LA_0LD1LB_0LF0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LF_0LG1RA_0RD1RB_0RF0LC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0RA_1LB0LF_1LG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LB_1RB0LA_1RB0RF_1RG1RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4051_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0LB_1LE0RB_1LA---_0LG1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0RB_1RE0LB_1RA---_0RG1LG_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD1RG_1LE1LA_0RB---_1RE0LC_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD1LG_1RE1RA_0LB---_1LE0RC_1RF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1LF_1RB0LE_1LC0LG_1LD1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1RF_1LB0RE_1RC0RG_1RD1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RF_0LE1LC_0LF0RA_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LF_0RE1RC_0RF0LA_0RA1RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RC0LC_1RF0RC_1RB1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LC0RC_1LF0LC_1LB1LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_0LA1LC_1LD1RC_0RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LF_0RA1RC_1RD1LC_0LG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4051_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_0LC0LG_0RB1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_0RC0RG_0LB1LB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_17 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_1LA0LE_0LD0LD_1RG1RB_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_1RA0RE_0RD0RD_1LG1LB_0LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LF_0LC0LE_0RB---_0LD1LC_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RF_0RC0RE_0LB---_0RD1RC_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1RD_0RC0LF_1LB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1LD_0LC0RF_1RB0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_20 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RE_0LA0LB_1LF1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LE_0RA0RB_1RF1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_21 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LA0RF_---0RE_0RF1RE_1LG0LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_1RA0LF_---0LE_0LF1LE_1RG0RB_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1RE0LD_1LF1LC_0LB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1LE0RD_1RF1RC_0RB1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_23 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA1RF_1LA0LE_1LD0RA_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_0RA1LF_1RA0RE_1RD0LA_0LE1LG_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4051_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG1RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
