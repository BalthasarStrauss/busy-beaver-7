(* CTL7D_5569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_00 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_0LG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RA0RE_1RF0RD_0RG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_01 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_1LG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RA0RE_1RF0RD_1RG1LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_02 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD0LD_0RE0RA_---1RF_1RB1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1RD0RD_0LE0LA_---1LF_1LB1LG_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_03 : ~halts (TM_from_str "1RB1LC_0LC0LA_1LD0LC_0RE0RF_1LA1RF_1RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RA_1RD0RC_0LE0LF_1RA1LF_1LG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_04 : ~halts (TM_from_str "1RB1LC_0LC0LB_0RF1RD_1RE1RG_1LF0RA_0RD1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_0LF1LD_1LE1LG_1RF0LA_0LD1RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_05 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RD1LB_0RE---_1RF1RE_1LG1LA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_0LD1RB_0LE---_1LF1LE_1RG1RA_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_06 : ~halts (TM_from_str "1RB1LC_0LC1RD_---0RD_1LE1RA_0LF0LG_1RF1LD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_---0LD_1RE1LA_0RF0RG_1LF1RD_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5569_07 : ~halts (TM_from_str "1RB1LC_0RC1RE_1RD0LA_1LE0RG_---1LF_1LC0LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1LD0RA_1RE0LG_---1RF_1RC0RC_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_08 : ~halts (TM_from_str "1RB1LC_1LA0LE_0RD1LE_1RF0RC_0LB0RC_1RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_0LD1RE_1LF0LC_0RB0LC_1LG1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LD_1RA1RB_0LG1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RD_1LA1LB_0RG1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_10 : ~halts (TM_from_str "1RB1LC_1LC0LG_1LD0LD_0RE0LC_1RF0RA_---1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1RD0RD_0LE0RC_1LF0LA_---1RB_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_0RC0LF_0RB1RE_1LG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0RD_0LC0RF_0LB1LE_1RG1RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_12 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LA1RD_0RF0RB_1LB1LD_1RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RA1LD_0LF0LB_1RB1RD_1LE1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_13 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD1LE_1LB0RG_---1LF_1LA1RG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD1RE_1RB0LG_---1RF_1RA1LG_0RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RC_0LE0LD_1RF0LC_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LC_0RE0RD_1LF0RC_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_15 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1RF_0LA0LE_1LA0RC_0RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1LF_0RA0RE_1RA0LC_0LG0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_16 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_1LE0LA_1LF1RE_0LG1LD_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LE_1RE0RA_1RF1LE_0RG1RD_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_17 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_18 : ~halts (TM_from_str "1RB1LD_1LC0LA_---0LD_1LE0LA_1LF1LG_1RG0RF_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_---0RD_1RE0RA_1RF1RG_1LG0LF_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_19 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LF1RA_1RE1RD_1LB0LG_0LE---_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1RF1LA_1LE1LD_1RB0RG_0RE---_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0RG1LE_0LF0LA_0RG---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_0LG1RE_0RF0RA_0LG---_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5569_21 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RB_0RF0LE_1LF0LD_0RC0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LB_0LF0RE_1RF0RD_0LC0RG_1LA0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5569_22 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RB_1LE0LA_1RF0LF_1RG0LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LB_1RE0RA_1LF0RF_1LG0RG_0RD1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_23 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RG_1RE0LB_1LF1RB_0RB0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LG_1LE0RB_1RF1LB_0LB0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5569_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1LG0LE_0RA1LA_1RG0LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA---_1RG0RE_0LA1RA_1LG0RB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
