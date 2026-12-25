(* CTL7D_900.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 900) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_900_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RB_0RE1RC_0LF0LC_1LG1RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LB_0LE1LC_0RF0RC_1RG1LA_0RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_0LG1LE_0LD0RB_0RB0RF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_0RG1RE_0RD0LB_0LB0LF_1LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LA0LE_1LF1RC_0LD0RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RA0RE_1RF1LC_0RD0LE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD0RC_1LB0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD0LC_1RB0LC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_04 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0LE_1LF0RA_1RC0LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0RE_1RF0LA_1LC0RC_0LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LF_1LE1LB_0LF0LE_1LA1LC_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1RF_1RE1RB_0RF0RE_1RA1RC_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_06 : ~halts (TM_from_str "1RB0LA_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_07 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LF_0RE0RG_1LE0LC_0LA0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RF_0LE0LG_1RE0RC_0RA0RC_0LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_900_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0LD1RE_1LA0RG_---1RE_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0RD1LE_1RA0LG_---1LE_0LE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD1RG_0RE---_0LF1LF_1LA1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1LD1LG_0LE---_0RF1RF_1RA1RE_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_0RD1LA_1LE0LG_0LA1LF_---0LE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0LD1RA_1RE0RG_0RA1RF_---0RE_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RA_1LE1RD_0LF0LA_1LD0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LA_1RE1LD_0RF0RA_1RD0LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_900_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD0LB_1RE0RC_1LA0RD_1LB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD0RB_1LE0LC_1RA0LD_1RB0LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LD1LB_0RE0LA_0RA0RF_1RD1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RD1RB_0LE0RA_0LA0LF_1LD1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_1RF0LE_1LD0LG_0RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_1LF0RE_1RD0RG_0LB0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG0LD_1RA1LD_1RF---_0RD1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG0RD_1LA1RD_1LF---_0LD1LG_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_17 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RG1LD_0LE1LA_1RF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_0LG1RD_0RE1RA_1LF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_18 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LE1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_19 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RG1LD_1LE0LC_1RB0LB_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0LG1RD_1RE0RC_1LB0RB_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_20 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RC_1RE1LF_1LD1RA_1LG1LD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LC_1LE1RF_1RD1LA_1RG1RD_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_21 : ~halts (TM_from_str "1RB0LA_1RC0LA_0RD1LG_1RE1LF_1LF0RB_1LC1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_0LD1RG_1LE1RF_1RF0LB_1RC1LF_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_900_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RG0LE_0RF1LE_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LG0RE_0LF1RE_1RA0RB_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_900_23 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RB0LE_1RF1LE_1RG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LB0RE_1LF1RE_1LG1RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_900_24 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_1RF1LE_0RA1LD_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_1LF1RE_0LA1RD_0LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
