(* CTL7D_3799.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3799) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD---_1RE1LB_1LA0LF_1RD0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD---_1LE1RB_1RA0RF_1LD0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_01 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_0LE1LA_1RC0LE_1LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LC_0RE1RA_1LC0RE_1RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LD_1RE1LG_1LA0LB_0LC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD0RD_1LE1RG_1RA0RB_0RC0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_03 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LD0RF_1LE0LE_0LA0LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1RD0LF_1RE0RE_0RA0RD_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_05 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RD_0RE1LB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LD_0LE1RB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_06 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RB_0LE1LE_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LB_0RE1RE_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_07 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RA_1RE1LE_1LA0LB_0LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LA_1LE1RE_1RA0RB_0RG0LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0LD_1RE0RB_1LA1RG_1LC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0RD_1LE0LB_1RA1LG_1RC0RF_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_09 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RB1RD_1RE1LD_1LB0RC_0LG1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LB1LD_1LE1RD_1RB0LC_0RG1RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3799_10 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RD0LB_0RA0RE_1RC---_1RG1RC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0LD0RB_0LA0LE_1LC---_1LG1LC_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_11 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD1LC_1LE1RF_1RA0LA_---0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RD1RC_1RE1LF_1LA0RA_---0RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3799_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0RD_0LE1RE_1LA0RE_0LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE0LD_0RE1LE_1RA0LE_0RA1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LF_0LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RF_0RG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3799_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RF0RE_1LB0RF_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LF0LE_1RB0LF_0LG1LD_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0LB---_1LA1RE_0LA1LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0RB---_1RA1LE_0RA1RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RA0LD_0LC0RE_1LB1RA_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LA0RD_0RC0LE_1RB1LA_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_17 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LF0RC_0LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RF0LC_0RA0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_18 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0RG_0LE0LA_1LG1LA_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0LG_0RE0RA_1RG1RA_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_19 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0RG_---0LE_0LF1RC_1RA1LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0LG_---0RE_0RF1LC_1LA1RB_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3799_20 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RG_1RE0LF_1RF0RF_1LD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LG_1LE0RF_1LF0LF_1RD0RA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_21 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1RE0RC_1LC---_1LA1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1LE0LC_1RC---_1RA1RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_22 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD---_1LE1LF_0RF0LD_0LG1LA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD---_1RE1RF_0LF0RD_0RG1RA_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_23 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3799_24 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
