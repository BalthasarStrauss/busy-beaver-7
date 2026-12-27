(* CTL7D_2577.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2577) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_00 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1RE0RC_0RB0RC_1LG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1LE0LC_0LB0LC_1RG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1LE_0LF1RE_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1RE_0RF1LE_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1LE_0RB1RE_0RB0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1RE_0LB1LE_0LB0LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD1LA_1RE0LD_1RB1RF_1RC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD1RA_1LE0RD_1LB1LF_1LC1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2577_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD1RG_0LA1RE_1LF0RA_0LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD1LG_0RA1LE_1RF0LA_0RD0RD_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0RE_1LA0LD_1RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0LE_1RA0RD_1LG0LC_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_06 : ~halts (TM_from_str "1RB1LC_0RC1RC_0RD0LD_1LE1RD_0LF0LG_1LA---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_0LD0RD_1RE1LD_0RF0RG_1RA---_0LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_07 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RA_1LE1RE_1RC0LF_---1LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LA_1RE1LE_1LC0RF_---1RG_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_08 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_1LD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE0LF_1RB1RB_0RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE0RF_1LB1LB_0LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LG_1RF1RE_0RF1RD_1LB---_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD0RG_1LF1LE_0LF1LD_1RB---_0LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0RG_1LF1RE_---0LD_1LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RC_1LF1RE_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RF_1RA0LC_1RF1LE_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LG_---0LE_0RC0LF_1RA0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RG_---0RE_0LC0RF_1LA0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RD_1LE0RD_0LB0RA_0RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1LD_1RE0LD_0RB0LA_0LG0RC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_15 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD1LE_1LA1RC_---0LF_1RC0LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD1RE_1RA1LC_---0RF_1LC0RC_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2577_16 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1RE0RG_1RF0RG_---0RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1LE0LG_1LF0LG_---0LD_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_17 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LF_0LA0RE_1LF1RD_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RF_0RA0LE_1RF1LD_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_0RG0RE_1RF1RB_0LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_0LG0LE_1LF1LB_0RG0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2577_19 : ~halts (TM_from_str "1RB1LC_1LB0LC_0RD0LF_1RE0RF_0RB1RE_0RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_0LD0RF_1LE0LF_0LB1LE_0LG1RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_20 : ~halts (TM_from_str "1RB1LC_1LB0RC_0LC0LD_1LE0RA_1RF0LD_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LC_0RC0RD_1RE0LA_1LF0RD_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_21 : ~halts (TM_from_str "1RB1LC_1LB1RC_1LD0RB_1LF1LE_0LF0LD_1RG1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_1RD0LB_1RF1RE_0RF0RD_1LG1RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RA0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LA0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RG1LA_1LA0RE_0RF0LG_1RA---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LG1RA_1RA0LE_0LF0RG_1LA---_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2577_24 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG1LD_1LE0LC_1RF0LD_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG1RD_1RE0RC_1LF0RD_1LA0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
