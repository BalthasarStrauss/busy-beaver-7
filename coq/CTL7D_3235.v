(* CTL7D_3235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE0LG_0RF1RE_1LB1RC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE0RG_0LF1LE_1RB1LC_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1LF0LG_1LG0RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1RF0RG_1RG0LD_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LA0LF_---1LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RA0RF_---1RG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RD0LE_1LA0LF_0LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LD0RE_1RA0RF_0RG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RD0LE_1LA0LF_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LD0RE_1RA0RF_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1RD_1LE1LD_1LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1LD_1RE1RD_1RB0RF_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1RD_1LE1LD_0LB0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1LD_1RE1RD_0RB0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_1LC0LG_---0LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_1RC0RG_---0RA_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3235_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LB0LD_1LE0LA_0RF1RC_1RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RB0RD_1RE0RA_0LF1LC_1LD1LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RE1LD_1LE---_1LC0LF_1LA1LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0LE1RD_1RE---_1RC0RF_1RA1RE_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA1RD_0RB1LE_---0RA_0RC0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA1LD_0LB1RE_---0LA_0LC0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_12 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LD1LC_0RA0LC_1RG0RF_1LC1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RD1RC_0LA0RC_1LG0LF_1RC1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE0LD_1RA0LF_0LA0RC_0LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE0RD_1LA0RF_0RA0LC_0RG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3235_15 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LG1LD_1RE0RG_---0RA_1RB1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_1RG1RD_1LE0LG_---0LA_1LB1LA_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_16 : ~halts (TM_from_str "1RB1LA_1LC1RG_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_17 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LD0LC_1RD0RE_0LF1RF_1LB---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_0RD0RC_1LD0LE_0RF1LF_1RB---_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_18 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_0RF0LA_0RD0RA_1RG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_0LF0RA_0LD0LA_1LG1RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3235_19 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD---_1LE0LD_0RF1RE_1LG1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD---_1RE0RD_0LF1LE_1RG1LG_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3235_20 : ~halts (TM_from_str "1RB1LA_1RC0LE_0LD0RF_0LG0LA_---1RF_1LD0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0RD0LF_0RG0RA_---1LF_1RD0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0RE0RA_1RF1LG_1LE---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_0LE0LA_1LF1RG_1RE---_0RA1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_22 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD---_1RE1RF_1LA0RA_1RG0LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD---_1LE1LF_1RA0LA_1LG0RB_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_23 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0LB_1RE0RB_0LB---_1LG1LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0RB_1LE0LB_0RB---_1RG1RB_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3235_24 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD1RB_1LF0RE_1LB0RC_1RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1RD1LB_1RF0LE_1RB0LC_1LA1RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
