(* CTL7D_4923.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4923) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0LD_1LB1RA_1RC1LF_0RC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0RD_1RB1LA_1LC1RF_0LC0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0LE_1RF0LC_0LB1RC_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0RE_1LF0RC_0RB1LC_0LA0LD_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RA_1LE0LE_1RF0LD_1RC0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LA_1RE0RE_1LF0RD_1LC0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_03 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1RF_1RA0LE_1LD0LD_1LG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1LF_1LA0RE_1RD0RD_1RG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD---_1RF1LE_0LF0LC_1RC0RA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD---_1LF1RE_0RF0RC_1LC0LA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_1RE1LD_---0LF_1RG0LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LE_1LE1RD_---0RF_1LG0RF_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4923_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RF_1LE0RA_1LC0LE_0RE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LF_1RE0LA_1RC0RE_0LE0RG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4923_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1LC0RC_1LA---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1RC0LC_1RA---_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_09 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RE_1RA0LE_0RF0LD_0LC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LE_1LA0RE_0LF0RD_0RC0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1LD---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1RD---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RF_1LA0LE_0LF0LC_0RA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LF_1RA0RE_0RF0RC_0LA0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_13 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LD1RG_---1RE_1LF0LF_1RC1LE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_0RD1LG_---1LE_1RF0RF_1LC1RE_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_14 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1LC_1RE0LF_0RA1LF_1RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LG_1RD1RC_1LE0RF_0LA1RF_1LB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_15 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD1RF_1LE1RA_0LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD1LF_1RE1LA_0RA1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_16 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_0LE1RG_1LA1LE_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_0RE1LG_1RA1RE_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_17 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE0LF_0RA0LD_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE0RF_0LA0RD_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_18 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LC1LD_1RE0LB_0LA1RF_1RG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RC1RD_1LE0RB_0RA1LF_1LG0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_19 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE0LG_1LF0LA_---0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE0RG_1RF0RA_---0RB_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_20 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE0RG_0LF0LA_---0LB_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE0LG_0RF0RA_---0RB_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_21 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE1RG_1LF0LA_---0LB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE1LG_1RF0RA_---0RB_0LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_22 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LG_1RE0LG_1LF0LA_---0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RG_1LE0RG_1RF0RA_---0RB_1LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF0LF_0LB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF0RF_0RB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4923_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RD1LE_0LA0LF_---1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LD1RE_0RA0RF_---1RG_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
