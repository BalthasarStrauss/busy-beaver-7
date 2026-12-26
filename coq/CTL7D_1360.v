(* CTL7D_1360.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1360) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_00 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RB0LD_1LE1LG_0LF0LE_1RF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LB0RD_1RE1RG_0RF0RE_1LF0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_01 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LA1LD_1RE0LD_1RG0RF_---1RD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_0RA1RD_1LE0RD_1LG0LF_---1LD_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_02 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LD0LC_1RD0RE_1RF0RG_0LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_0RD0RC_1LD0LE_1LF0LG_0RB---_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_03 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD0LC_1RE1RD_1RB0RF_1RA1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1RD0RC_1LE1LD_1LB0LF_1LA1LG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_04 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LE0RD_---0RB_0LF1LD_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1RE0LD_---0LB_0RF1RD_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_05 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_0RB0LE_0RF0LC_1RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_0LB0RE_0LF0RC_1LE0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_0RB0LE_0RF0LC_1RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_0LB0RE_0LF0RC_1LE1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_07 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_0RE0LF_1LC---_0RG0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_0LE0RF_1RC---_0LG0RC_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_08 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_1RC0LE_0RF0LC_1RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_1LC0RE_0LF0RC_1LE1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_09 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RD0LC_0RE1LA_0RF0RD_1RG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LD0RC_0LE1RA_0LF0LD_1LG0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_10 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RD0LC_0RE1LA_0RF0RD_1RG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LD0RC_0LE1RA_0LF0LD_1LG0LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_11 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE0LD_0LB0LC_1RF0RF_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LE0RD_0RB0RC_1LF0LF_0LA0RG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_12 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE0LD_0RB0LF_1LB1LA_0RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LE0RD_0LB0RF_1RB1RA_0LG0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_13 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE1LD_0LB1LF_0RA1RE_---0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LE1RD_0RB1RF_0LA1LE_---0RG_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RB---_0LF0RA_1LB0LG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RB_1LB---_0RF0LA_1RB0RG_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_15 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_1RB1LC_1RA1RF_1LG0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_1LB1RC_1LA1LF_1RG0LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1360_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LE1LD_1RE0LG_---0RF_1RD1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RE1RD_1LE0RG_---0LF_1LD1LA_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RB1LD_1LC1LF_---0RA_0LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1LB1RD_1RC1RF_---0LA_0RD0RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_18 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1RE1LB_1RD0RA_1LG0RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1LE1RB_1LD0LA_1RG0LG_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_19 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RE0LD_0LC0LG_1RA---_0RA1LB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LE0RD_0RC0RG_1LA---_0LA1RB_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_20 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RE0LD_0LC0LG_1RA---_0RG1LB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LE0RD_0RC0RG_1LA---_0LG1RB_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_21 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LE0LD_1LB1LG_1RF0LC_1LA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RE0RD_1RB1RG_1LF0RC_1RA0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_22 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LE0LD_1LC0RG_0RF1LB_---0RA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RE0RD_1RC0LG_0LF1RB_---0LA_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LE0LD_1LC0RG_0RF1LB_---0RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RE0RD_1RC0LG_0LF1RB_---0LA_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1360_24 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RD0LB_0RG1RE_0RA0RD_1LA1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1LD0RB_0LG1LE_0LA0LD_1RA1RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
