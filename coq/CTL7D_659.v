(* CTL7D_659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_1RE1LD_1RA1LC_0RG0RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_1LE1RD_1LA1RC_0LG0LC_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LD_1LE1LD_1RB0LC_0RA1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1RD_1RE1RD_1LB0RC_0LA1LG_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF1LG_1RA0LF_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF1RG_1LA0RF_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1RG0RE_1RD0LF_1LE0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1LG0LE_1LD0RF_1RE0RE_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0LE0LD_0RF0LC_1RF0RA_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0RE0RD_0LF0RC_1LF0LA_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF1LC_0RF0LC_1RA0LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0RF1RC_0LF0RC_1LA0RF_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE0LD_1LF1LE_0RF0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE0RD_1RF1RE_0LF0RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LC_1RE0RC_0RA0LF_0LD0LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RC_1LE0LC_0LA0RF_0RD0RD_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_09 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RA_1RE0LF_1LB0LD_1RG0LD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LA_1LE0RF_1RB0RD_1LG0RD_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_1RE0LE_1LC0RF_1RC1RB_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_1LE0RE_1RC0LF_1LC1LB_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_11 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE0LG_1RF0LE_0LC0RD_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1RE0RG_1LF0RE_0RC0LD_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_12 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LB0LE_1LF1LC_0LA0LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RB0RE_1RF1RC_0RA0RG_0RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RG1RA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LG1LA_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_659_14 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RF_1LE1LD_0RC0LG_0RB0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LF_1RE1RD_0LC0RG_0LB0LG_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RF_1LE1LD_0LF0LE_0RA0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LF_1RE1RD_0RF0RE_0LA0LG_1LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_16 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0LB_1LF0RA_1LC0LC_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0RB_1RF0LA_1RC0RC_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_659_17 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LF_1RF0RE_0RF1RG_1LA1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0RF_1LF0LE_0LF1LG_1RA1LC_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_18 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_0LE0RE_1RF1LG_0RC0RA_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LD1RC_0RE0LE_1LF1RG_0LC0LA_1LG1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_19 : ~halts (TM_from_str "1RB0LA_0LC0LG_1LB1RD_1RE1RF_1LE0RD_1LF1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RG_1RB1LD_1LE1LF_1RE0LD_1RF1RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_20 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LF1RD_1RE1LA_1RC---_1LG0LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RF1LD_1LE1RA_1LC---_1RG0RF_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_21 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0LC_1LE0RG_0LG1LF_0LE0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0RC_1RE0LG_0RG1RF_0RE0RD_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_22 : ~halts (TM_from_str "1RB0LA_0RC0LD_0RD1RA_1LE0LA_1LF0RB_0LB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_0LD1LA_1RE0RA_1RF0LB_0RB0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_23 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_659_24 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA0RE_1RE1LC_0RF0RG_1LF1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA0LE_1LE1RC_0LF0LG_1RF1LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
