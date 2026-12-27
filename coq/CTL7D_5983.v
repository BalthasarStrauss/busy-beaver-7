(* CTL7D_5983.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5983) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5983_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA1LE_1LF0LC_1LA0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA1RE_1RF0RC_1RA0LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5983_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA1RE_1RF0RC_1RA0LA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RB_0RB0LE_0LE0LF_0LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LB_0LB0RE_0RE0RF_0RC0RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5983_03 : ~halts (TM_from_str "1RB0RG_0LC0LA_0RA1LD_1RE0LF_1LD1RD_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_0LA1RD_1LE0RF_1RD1LD_1LA0RD_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_04 : ~halts (TM_from_str "1RB0RG_0LC0LE_---0RD_0RE1LE_1LD1LF_1RA0LB_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_---0LD_0LE1RE_1RD1RF_1LA0RB_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LG1LD_1LA1LE_---1RF_1LC0RF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RG1RD_1RA1RE_---1LF_1RC0LF_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_06 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE1LE_0LD1RA_0LC1RE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE1RE_0RD1LA_0RC1LE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5983_07 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LB1RD_1LE---_0RB0LF_1LF1LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RB1LD_1RE---_0LB0RF_1RF1RA_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_08 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_0LE1LC_1RF1LD_1RA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_0RE1RC_1LF1RD_1LA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC0LF_1RA0LC_1LE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_0RC0RF_1LA0RC_1RE---_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RB1LE_1LG0LD_---1RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LB1RE_1RG0RD_---1LG_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_0RC1LF_1RA---_1LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_0LC1RF_1LA---_1RG0RC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_0RE1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_0LE1RE_1RF0RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1LC1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1RC1RE_1RF0RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_15 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RG0LD_1RA0LE_1RC0LF_0RF1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LG0RD_1LA0RE_1LC0RF_0LF1LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_16 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RF_1LE1LB_0LE1RB_1LF0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LF_1RE1RB_0RE1LB_1RF0LA_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_17 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_1RB0LE_0LE1RD_1LF0RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_1LB0RE_0RE1LD_1RF0LA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_18 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_0LE0LC_1RA1RG_1LG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_0RE0RC_1LA1LG_1RG1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_19 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LE_---0LC_1LF1RE_0RB1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RE_---0RC_1RF1LE_0LB1RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_20 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_0RA0LE_1RB1LA_1RC---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LE_0LA0RE_1LB1RA_1LC---_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_21 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA0RG_0RA0LF_0RD1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA0LG_0LA0RF_0LD1RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_22 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD0RB_1LD1LE_1LF---_0LF0RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD0LB_1RD1RE_1RF---_0RF0LG_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_23 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LA0LD_1RE0LG_1RF---_0RC0RB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0RA0RD_1LE0RG_1LF---_0LC0LB_0LG0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5983_24 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA0LB_1LG0RE_1RF0LA_1RB1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA0RB_1RG0LE_1LF0RA_1LB1LE_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
