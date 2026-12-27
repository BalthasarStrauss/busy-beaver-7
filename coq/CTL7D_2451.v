(* CTL7D_2451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_00 : ~halts (TM_from_str "1RB1LF_1LC0LF_0LD1RD_1RG1LE_---0RA_1LB0RD_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0RD1LD_1LG1RE_---0LA_1RB0LD_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LB_1RE0LC_1RA---_1RF1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RB_1LE0RC_1LA---_1LF1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2451_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF1LD_0RE0LA_---1RA_1RG1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF1RD_0LE0RA_---1LA_1LG1RG_0RC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_1LA0LE_0RA0LE_1LG---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_1RA0RE_0LA0RE_1RG---_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2451_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0RC_1LE1LA_1RD---_0LG0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RD0LC_1RE1RA_1LD---_0RG0RD_1LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LC_0RE1RF_1LA1RA_0LA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD0RC_0LE1LF_1RA1LA_0RA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RA0LD_1RE0LE_0RB0LG_1RE1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LA0RD_1LE0RE_0LB0RG_1LE1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---1LB_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---1RB_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LE_0RE0RG_1RF1RA_1LC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RE_0LE0LG_1LF1LA_1RC0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0LF_1RE---_0LA0RG_1LA0LA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0RF_1LE---_0RA0LG_1RA0RA_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2451_10 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_0LB0RE_1LB0LF_1LE1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_0RB0LE_1RB0RF_1RE1RA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_11 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD1LC_1RE1LF_0RB1RE_0LA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RD1RC_1LE1RF_0LB1LE_0RA1LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_12 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_0RE0LA_1RC1RC_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_0LE0RA_1LC1LC_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LE1LA_1LC1RD_---1LF_1LA0RG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RE1RA_1RC1LD_---1RF_1RA0LG_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_14 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LA1LD_1LE0RF_1RD1LB_0RB1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_0RA1RD_1RE0LF_1LD1RB_0LB1LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_15 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RB1LD_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1LB1RD_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_16 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RF_1LE0RD_0LG1LF_1RC0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LF_1RE0LD_0RG1RF_1LC0LA_1LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2451_17 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RE_1LE1LE_1RF0LA_1LA0RE_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LE_1RE1RE_1LF0RA_1RA0LE_1RD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_18 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2451_19 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RF_0RE0LC_0RF---_1RG0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LF_0LE0RC_0LF---_1LG0LG_0RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_20 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LA_1LE0RB_1LA1LD_0RG1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0RA_1RE0LB_1RA1RD_0LG1RC_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_21 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_0LB1RF_1LE1LD_1LA0RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_0RB1LF_1RE1RD_1RA0LD_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_22 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_1LE---_1LF1LC_1LA0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LA_1RE---_1RF1RC_1RA0RG_0RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_23 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1LF_1LE0LA_1LA0LC_0RD0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1RF_1RE0RA_1RA0RC_0LD0RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2451_24 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0LC_1RE1LA_---0RF_1LD1RF_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0RC_1LE1RA_---0LF_1RD1LF_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
