(* CTL7D_888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_00 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RA_1LE0RF_1RA0LD_1LG1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0LA_1RE0LF_1LA0RD_1RG1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RB_1RE---_1RF0LG_0LA0RC_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD1LB_1LE---_1LF0RG_0RA0LC_0RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LD1RD_1RE0RF_1LA0RG_1LB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RD1LD_1LE0LF_1RA0LG_1RB0RA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LA0RD_1RD---_0LG1LD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD1LE_0RA0LD_1LD---_0RG1RD_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_04 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LA_1LE0LE_0LF0LD_1LG0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RA_1RE0RE_0RF0RD_1RG0RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_05 : ~halts (TM_from_str "1RB1LB_0RC0RD_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LD_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_06 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0LE_0LE0LF_1LF0RC_1RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0RE_0RE0RF_1RF0LC_1LG0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_07 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1LG_1RB0LF_0LC1RB_0LA1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD1RG_1LB0RF_0RC1LB_0RA1RC_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_08 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD0LE_0LC---_1RA1LF_0RD1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD0RE_0RC---_1LA1RF_0LD1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LG_0RE1RA_1LF---_1LC1LA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RG_0LE1LA_1RF---_1RC1RA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1LF_1RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1RF_1LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RC_1LE0LG_0LF0LE_0RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1LC_1RE0RG_0RF0RE_0LA0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RC_1LE0RF_0LF0LE_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1LC_1RE0LF_0RF0RE_0LA0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1RC_1LE1LG_0LF0LE_0RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1LC_1RE1RG_0RF0RE_0LA0RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_15 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RE_0LE1LG_1RB1RF_0LD---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LE_0RE1RG_1LB1LF_0RD---_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_16 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RE_1LE0LC_1LF0LB_0RA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LE_1RE0RC_1RF0RB_0LA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_17 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RE_1LE0LC_1LF0LB_0RC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LE_1RE0RC_1RF0RB_0LC0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_18 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LA_1LE0LB_1LF0LD_1LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RA_1RE0RB_1RF0RD_1RB1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_19 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LA_1LE0LB_1RF0LD_0LA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RA_1RE0RB_1LF0RD_0RA1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_888_20 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LA_1LE0LB_1RF0LD_1LB1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RA_1RE0RB_1LF0RD_1RB1RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_21 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_22 : ~halts (TM_from_str "1RB1LB_0RC1LA_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_23 : ~halts (TM_from_str "1RB1LB_0RC1LA_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_888_24 : ~halts (TM_from_str "1RB1LB_0RC1LA_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
