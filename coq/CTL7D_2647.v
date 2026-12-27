(* CTL7D_2647.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2647) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_00 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1LE_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1RE_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2647_01 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RE_0RF1LC_---0LD_1LG0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LE_0LF1RC_---0RD_1RG0RG_1LG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2647_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0RG_1RE0LE_1LF0RA_0LD1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0LG_1LE0RE_1RF0LA_0RD1RC_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_03 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1RC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_04 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF1LD_1RD1LE_1RC1LB_1RA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF1RD_1LD1RE_1LC1RB_1LA0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_05 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RE0LD_1LC0RF_1RF0RC_1LB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1LE0RD_1RC0LF_1LF0LC_1RB1LA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_06 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LA1LC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC1LF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC1RF_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_08 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD---_1LE1RG_0LF0LB_1RA0LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1RD---_1RE1LG_0RF0RB_1LA0RB_1LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0LE_0LE0LF_1RA0LC_1LE0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD0RE_0RE0RF_1LA0RC_1RE0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LC1RD_0RF1RE_1RA1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1RC1LD_0LF1LE_1LA1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_12 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LF_0RE0LF_0LE1RA_1RD1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD0RF_0LE0RF_0RE1LA_1LD1RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_13 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LF1LD_1RE1LC_---0RD_1RG1LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RF1RD_1LE1RC_---0LD_1LG1RB_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LA1LD_1RC0LE_1RF0LD_1RA---_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0RA1RD_1LC0RE_1LF0RD_1LA---_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_15 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LD_1LA1LC_1LB1RF_1RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RD_1RA1RC_1RB1LF_1LA1LF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_16 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_0RF1RG_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_0LF1LG_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_17 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF0LC_1LB1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF0RC_1RB1LB_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_0LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_0RE0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_19 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_20 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_0LB1LD_1RF1RB_---0RA_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_0RB1RD_1LF1LB_---0LA_0LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE1LD_1LC0LC_0RF0LC_1RB---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE1RD_1RC0RC_0LF0RC_1LB---_0LF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_22 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RG0RD_---1RE_1LF0LF_1LC1LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LG0LD_---1LE_1RF0RF_1RC1RE_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LA1LD_1LA0LC_---0RF_1LA0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RA1RD_1RA0RC_---0LF_1RA0LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2647_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB0LD_0RD1RF_0RB0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB0RD_0LD1LF_0LB0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
