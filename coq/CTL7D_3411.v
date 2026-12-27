(* CTL7D_3411.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3411) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1RE1LF_---1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1LE1RF_---1RG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RB1LC_0RA1RA_1RD0LF_1RD0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LB1RC_0LA1LA_1LD0RF_1LD0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE0LD_1LB0RG_0RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE0RD_1RB0LG_0LA1RD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1LC_1RA0RA_0LF0LE_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1RC_1LA0LA_0RF0RE_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RG1RD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LG1LD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1LD_1LE---_1RF0LG_0RF0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RD1RD_1RE---_1LF0RG_0LF0LA_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_06 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LE1LD_1LE---_1RF0LG_0RF0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RE1RD_1RE---_1LF0RG_0LF0LA_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3411_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1LC1RG_1LG1LF_1RE1LC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_1RC1LG_1RG1RF_1LE1RC_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_08 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD---_1LA1LG_1LF0LB_1RD1RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD---_1RA1RG_1RF0RB_1LD1LA_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1RA_1LE0RG_0LB1LA_---0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD1LA_1RE0LG_0RB1RA_---0RA_1LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3411_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0RB1LE_0RF1LA_0LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_0LB1RE_0LF1RA_0RA0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LF_1RE1LD_---0LC_1RG1LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RF_1LE1RD_---0RC_1LG1RA_1RC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1RC_1RE1RF_1LA0LA_0RA1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD1LC_1LE1LF_1RA0RA_0LA1LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LA_1RD0RA_1LA1RC_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RA_1LD0LA_1RA1LC_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_15 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RD_0LG0LA_1LA1LC_1RC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LD_0RG0RA_1RA1RC_1LC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_16 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LE1RF_0LA1LD_---1LA_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RE1LF_0RA1RD_---1RA_1RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_17 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE0RE_1LA0LA_1RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE0LE_1RA0RA_1LA0RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_18 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE0RE_1LA0LA_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE0LE_1RA0RA_1LA0RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_19 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1RD_0RC1LF_1LA0RF_0LA0RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LE1LD_0LC1RF_1RA0LF_0RA0LG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_20 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC1RD_1LA0RB_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC1LD_1RA0LB_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_21 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RA_0LD1RE_1LE0LA_0RG0RF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LA_0RD1LE_1RE0RA_0LG0LF_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_22 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD0RB_0RE1RA_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD0LB_0LE1LA_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_23 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RD_0RE0RE_1LF1RC_0LA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD1LD_0LE0LE_1RF1LC_0RA0RB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3411_24 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RA_1LE1RG_1LB0LF_0LE0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LA_1RE1LG_1RB0RF_0RE0LC_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
