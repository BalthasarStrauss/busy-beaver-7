(* CTL7D_3569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_00 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0LB_1RE1LG_1LF1RB_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD0RB_1LE1RG_1RF1LB_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3569_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE0RA_0LG1LF_0LA---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE0LA_0RG1RF_0RA---_1RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_02 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1LD_1RE1LG_1LF0LB_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD1RD_1LE1RG_1RF0RB_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0LF_0RE1RG_0LA1LF_1RC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0RF_0LE1LG_0RA1RF_1LC1RE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RE_1LA0LA_1LF0LG_0RA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LE_1RA0RA_1RF0RG_0LA1RE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RF_1LE0LA_1LB0LD_0RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LF_1RE0RA_1RB0RD_0LG0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_06 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LF_1LA0LA_1RB0LE_1LF0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RF_1RA0RA_1LB0RE_1RF0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_1RB0LA_1RG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_1LB0RA_1LG1RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_0RF0LA_1RG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_0LF0RA_1LG1RA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD---_0LE1RA_1RF1LF_1RD1LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0LD---_0RE1LA_1LF1RF_1LD1RG_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_10 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD1RF_0RE1LG_1LA1RD_0LA1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD1LF_0LE1RG_1RA1LD_0RA1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD---_1LA0LA_0RG0RF_1RE1RF_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_0RD---_1RA0RA_0LG0LF_1LE1LF_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_12 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD1RD_0RE1LG_1LA1RD_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD1LD_0LE1RG_1RA1LD_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_13 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RF_0LE1LA_0LA1LE_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_0RD1LF_0RE1RA_0RA1RE_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3569_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LC1LA_1RF1LE_0LF0LA_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RC1RA_1LF1RE_0RF0RA_0LD1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_15 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_1RB1LE_1LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_1LB1RE_1RA1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LF0RG_---0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RF0LG_---0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_0LE0RF_1RB1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_0RE0LF_1LB1LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_18 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LC0RG_---1LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RC0LG_---1RE_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1LE_1LA1LD_0RF1RF_0RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1RE_1RA1RD_0LF1LF_0LG1LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_20 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RE_0LE0LD_0RF1LD_1RA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LE_0RE0RD_0LF1RD_1LA1RD_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_21 : ~halts (TM_from_str "1RB0LD_1LC---_1RB1RD_1LF0RE_1RF0RC_1LE0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LB1LD_1RF0LE_1LF0LC_1RE0RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_22 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1LD_1RE0LA_1LD1RF_0RG0LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LG1RD_1LE0RA_1RD1LF_0LG0RG_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_23 : ~halts (TM_from_str "1RB0LD_1LC0LC_1RE0LD_1LB1LG_0RF0RA_0RA1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_1LE0RD_1RB1RG_0LF0LA_0LA1LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3569_24 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD1LB_1LG0RE_---0RF_0LA0RC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD1RB_1RG0LE_---0LF_0RA0LC_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
