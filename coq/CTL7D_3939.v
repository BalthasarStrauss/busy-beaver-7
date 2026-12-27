(* CTL7D_3939.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3939) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_00 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_01 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1LE1RA_1LB0LF_1LE0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LG_1RE1LA_1RB0RF_1RE0RE_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_02 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_1RF0LE_1LD1LB_0RE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_1LF0RE_1RD1RB_0LE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_03 : ~halts (TM_from_str "1RB---_1RC1RE_0RD1RC_1LE0RB_0LF0LD_1LG1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD1LC_1RE0LB_0RF0RD_1RG1RE_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_1LB1LE_0LD1LC_0RG0LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LA_1RB1RE_0RD1RC_0LG0RF_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_06 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_0LE0RE_0LF1LD_0RG0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_0RE0LE_0RF1RD_0LG0RE_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_07 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0LE_1LF0RA_1RC0LC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0RE_1RF0LA_1LC0RC_0LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_08 : ~halts (TM_from_str "1RB0LA_0LC---_0LA1LD_1RE1LD_0LF0RF_1RG1LC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_0RA1RD_1LE1RD_0RF0LF_1LG1RC_0LD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_09 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD0RG_1LE0RA_0RA1LF_0LD1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD0LG_1RE0LA_0LA1RF_0RD1RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_10 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD1RA_1LB1RF_1RA1LA_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD1LA_1RB1LF_1LA1RA_1LD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_11 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD1RA_0LE---_1LG1LF_0RB0LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD1LA_0RE---_1RG1RF_0LB0RD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_12 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LC0LD_0LE0LG_1RE1LB_1LA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RC0RD_0RE0RG_1LE1RB_1RA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_13 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD0RB_1RE1RA_1LF1LA_---1LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD0LB_1LE1LA_1RF1RA_---1RG_0LC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_14 : ~halts (TM_from_str "1RB0LA_1LC---_0RF1LD_0RE1RA_0RC1RE_1LG1RA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LF1RD_0LE1LA_0LC1LE_1RG1LA_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_15 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LF0RD_1RA0RE_0LF0LC_1LA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RF0LD_1LA0LE_0RF0RC_1RA1RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_16 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0RC_1RF1RG_1RA1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0LC_1LF1LG_1LA1RC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_17 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_18 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD1RF_1RE---_1LA1RA_0LG0RB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_0LD1LF_1LE---_1RA1LA_0RG0LB_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_19 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD---_0RE0LG_1RF0RA_1LD0RG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD---_0LE0RG_1LF0LA_1RD0LG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_20 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD1RE_1LE1LD_1LA0RC_1LG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD1LE_1RE1RD_1RA0LC_1RG1RF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3939_21 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RB_1LB1LE_0LD0LF_0LE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LB_1RB1RE_0RD0RF_0RE---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_22 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RD_1RG0LE_1RF1LE_0RA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LD_1LG0RE_1LF1RE_0LA1RD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_23 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LD0RF_0LE1LD_1LB0RA_0LD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RD0LF_0RE1RD_1RB0LA_0RD1LG_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3939_24 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD0RF_1LD0LE_1LA1RC_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD0LF_1RD0RE_1RA1LC_1LG---_0LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
