(* CTL7D_2543.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2543) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_00 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RG_0LF0LA_0LD---_1RC1LC_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LG_0RF0RA_0RD---_1LC1RC_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RG_0LF0LA_0LD---_1RG1LC_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LG_0RF0RA_0RD---_1LG1RC_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_1LE1LD_1RF0LC_1RB0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_1RE1RD_1LF0RC_1LB0LA_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RE_1RG0LE_1RD1LF_1LD1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LE_1LG0RE_1LD1RF_1RD1RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1LA0LD_0LF0LA_1LG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_1RA0RD_0RF0RA_1RG0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_05 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RD_0RG1LE_0LA1LF_0RC1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LD_0LG1RE_0RA1RF_0LC1RA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD1LC_0LA1LA_1RB1LF_1RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD1RC_0RA1RA_1LB1RF_1LG1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LE_1RE0LC_0LD0LB_1RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RE_1LE0RC_0RD0RB_1LA1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RD_0LG0LA_1LA1LC_0LA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LD_0RG0RA_1RA1RC_0RA1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RD_1LG0LA_1LA1LC_0LA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LD_1RG0RA_1RA1RC_0RA1LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1LF0LC_0LD0LB_0RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1RF0RC_0RD0RB_0LG---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LE0RF_0LA1LD_---1LD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RE0LF_0RA1RD_---1RD_1RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RE_0LA0RA_1LD1RF_1RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LE_0RA0LA_1RD1LF_1LB0RG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_14 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD0RB_1LE0LE_1LG0RA_0LD---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD0LB_1RE0RE_1RG0LA_0RD---_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_15 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_1LC1RD_1LA0RF_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1RA_1RC1LD_1RA0LF_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_16 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_1LB0RD_0RF1LG_0LD0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0LD_1RB0LD_0LF1RG_0RD0LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_17 : ~halts (TM_from_str "1RB1LF_0LC1RC_0RD1RC_1LE1RC_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LC_0LD1LC_1RE1LC_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_18 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LA_1LE0RA_1LA1LC_1LD1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RA_1RE0LA_1RA1RC_1RD1RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2543_19 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1LE0RD_0LF1LB_0LA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LF_1RE0LD_0RF1RB_0RA1RD_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2543_20 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1LE0RD_0LF1LB_0LA1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LF_1RE0LD_0RF1RB_0RA1RD_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_21 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD---_1RE1LB_1LA0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD---_1LE1RB_1RA0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_22 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RG1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LG1LG_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_23 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RD_0LE0RA_1LA1LD_0LG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LD_0RE0LA_1RA1RD_0RG---_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2543_24 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RG_0LE---_1RD1RC_1RE0LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LG_0RE---_1LD1LC_1LE0RA_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
