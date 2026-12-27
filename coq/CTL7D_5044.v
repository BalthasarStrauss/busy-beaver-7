(* CTL7D_5044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RB0LE_1RF0LD_1RB---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LD_1LB0RE_1LF0RD_1LB---_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LA_0LE0LF_0LA1LF_1LD0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0RA_0RE0RF_0RA1RF_1RD0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_02 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD0RE_1LB0LB_0RG0RF_---1RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1LD0LE_1RB0RB_0LG0LF_---1LC_0RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_0RF0LA_1RB0RD_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LB_0LF0RA_1LB0LD_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_04 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_1RE0LA_0RD0LF_0RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LB_1LE0RA_0LD0RF_0LE1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RG_1RE1LA_0LA0RF_1RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LG_1LE1RA_0RA0LF_1LB0RD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_06 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RA_0RE0LD_0LF0RF_1RG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LA_0LE0RD_0RF0LF_1LG1RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5044_07 : ~halts (TM_from_str "1RB1LD_1RC1RC_0LD1RG_0LF1LE_0RG1LF_1LA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_0RD1LG_0RF1RE_0LG1RF_1RA0LE_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_08 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_0RF0LA_1RC0LA_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LE_0LF0RA_1LC0RA_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_09 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_1RE0LA_1RC0LF_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LE_1LE0RA_1LC0RF_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LC0RD_1LA0RE_1LF0LG_---0LA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RC0LD_1RA0LE_1RF0RG_---0RA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5044_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_1RC1LE_0LC---_1LG1LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LG_1LC1RE_0RC---_1RG1RC_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1RF_0RC1LE_1LD0LD_1RD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1LF_0LC1RE_1RD0RD_1LD1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1LE0LG_0LF0LE_1LA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1RE0RG_0RF0RE_1RA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1LE1RB_0LF0LE_1LA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1RE1LB_0RF0RE_1RA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_15 : ~halts (TM_from_str "1RB1LE_0LC0RC_1LA0RD_1LB1RG_---1LF_0LA0LE_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1RA0LD_1RB1LG_---1RF_0RA0RE_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5044_16 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LG0RD_1RE---_1LA0LA_0RC1RB_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RG0LD_1LE---_1RA0RA_0LC1LB_0RC0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_17 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RG0LD_---0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_1LG0RD_---0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_18 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LD1LC_0LE0LA_1RF0LA_1RB0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RD1RC_0RE0RA_1LF0RA_1LB0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_19 : ~halts (TM_from_str "1RB1LE_0LC1RC_0RG1RD_1LA1RB_1LF0LA_1RD0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_0LG1LD_1RA1LB_1RF0RA_1LD0LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_20 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RE1LD_1LC0LA_1LD1LA_1RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_0LE1RD_1RC0RA_1RD1RA_1LG1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_21 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA0RG_0LA0LC_0RC1RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA0LG_0RA0RC_0LC1LD_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LA_1LE1RG_1LC0LF_1LE0LF_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RA_1RE1LG_1RC0RF_1RE0RF_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_23 : ~halts (TM_from_str "1RB1LE_0RC0LC_0LD1RA_1LE1LD_1LF1LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_0RD1LA_1RE1RD_1RF1RF_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5044_24 : ~halts (TM_from_str "1RB1LE_0RC0LC_0RD1RD_1LA1RF_0LF1LG_1RC0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_0LD1LD_1RA1LF_0RF1RG_1LC0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
