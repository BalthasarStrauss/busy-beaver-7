(* CTL7D_2890.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2890) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_0RE0RD_1LF1RE_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_0LE0LD_1RF1LE_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE0LA_1LF0LC_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RA_1RE0RA_1RF0RC_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RG1RD_1LE1RB_0LA1LF_1LE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LG1LD_1RE1LB_0RA1RF_1RE0RE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_03 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RC1LA_1RD0LD_1RG1LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0RF1LD_0LC1RA_1LD0RD_1LG1RF_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_04 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LA_0LB1LD_0RG1RF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RA_0RB1RD_0LG1LF_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_06 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD0LC_0RE0LA_1LB0LF_1RF0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1RD0RC_0LE0RA_1RB0RF_1LF0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1RC_1LA0RA_1LF0LC_0LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1LC_1RA0LA_1RF0RC_0RG1RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LA_0LG1RE_1RF0LC_1LD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RA_0RG1LE_1LF0RC_1RD0LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_1RF0RG_0LE1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_1LF0LG_0RE1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE1RB_1LA1LE_1RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RC_1RE1LB_1RA1RE_1LG1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_12 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LD0LB_1RE1RA_---0RF_1RD1RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1RD0RB_1LE1LA_---0LF_1LD1LG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2890_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG1LD_1LA0RD_1RE1LF_0LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LG1RD_1RA0LD_1LE1RF_0RB0RG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_14 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1LE1LE_1LF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LG_1RE1RE_1RF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_15 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1LG_0RF1LA_1RD0LD_1LB1RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD1RG_0LF1RA_1LD0RD_1RB1LD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_16 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_1RC0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_1LC0LG_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_17 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_0RE0RA_1LF1LG_0LA0RG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_0LE0LA_1RF1RG_0RA0LG_0RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_18 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RG_0LE1RB_1RF1LA_1LB---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LG_0RE1LB_1LF1RA_1RB---_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_19 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD---_1RF1LE_1LD0RA_0RE1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD---_1LF1RE_1RD0LA_0LE1LG_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2890_20 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD1LD_1LA1RF_0LA1LA_0RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1LD1RD_1RA1LF_0RA1RA_0LA0RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LE0RC_1LA0LF_1LE1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RE0LC_1RA0RF_1RE1RE_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_22 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1LE1RD_0LA0LF_1RA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1RE1LD_0RA0RF_1LA1RA_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2890_23 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_0LG0LA_0RB0LD_1RD1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LF_0RG0RA_0LB0RD_1LD1RA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2890_24 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0LG_0RF1LA_1LA0LA_1LE1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0RG_0LF1RA_1RA0RA_1RE1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
