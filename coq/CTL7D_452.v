(* CTL7D_452.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 452) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1LA0RE_0RF0LA_0LD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RD_1RA0LE_0LF0RA_0RD0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_01 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RF_1LE0RE_1LB0LB_1LD0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LF_1RE0LE_1RB0RB_1RD0LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RF_1LA1LD_1LF0LG_1RC1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LF_1RA1RD_1RF0RG_1LC1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0LD_1LA1RF_1LA0LE_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0RD_1RA1LF_1RA0RE_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_04 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LC0RD_0LE1RA_1RF0LA_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0RC0LD_0RE1LA_1LF0RA_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD---_1LE0LE_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD---_1RE0RE_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LE0LA_1RA0LA_0RD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_0RE0RA_1LA0RA_0LD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RF_1LA0LA_0RD1RG_0LF0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LF_1RA0RA_0LD1LG_0RF0LE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_08 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RG_1LE1RA_0LF0RE_1LA0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LG_1RE1LA_0RF0LE_1RA0LD_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RE_0LF0LA_0RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LE_0RF0RA_0LA1RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0LG_1LE0RB_1LF1LD_0RC1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0RG_1RE0LB_1RF1RD_0LC1RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_452_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RF_0LE1LD_1LB0RA_0LD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LF_0RE1RD_1RB0LA_0RD1LG_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1RF_1LD1RA_1RC0LA_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD1LF_1RD1LA_1LC0RA_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RA_1LA0LD_1LF0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1LA_1RA0RD_1RF0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LC0RD_1LE---_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RC0LD_1RE---_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_15 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RE_0LE1LE_1LA0LD_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LE_0RE1RE_1RA0RD_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RB1LA_1RD0LA_0RG0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1LB1RA_1LD0RA_0LG0LE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE0RG_1LF0LF_1RC0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE0LG_1RF0RF_1LC0RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_1LA1RF_1RD0LF_1RA1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_1RA1LF_1LD0RF_1LA1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1LE1RC_1LC0LF_1LE0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LA_1RE1LC_1RC0RF_1RE0RB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_0LE1LC_1RF1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LD_0RE1RC_1LF1RE_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_1LE1LA_0LF1RC_0RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LE_1RE1RA_0RF1LC_0LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LA_1LA0RC_1RF1LC_0RA---_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RA_1RA0LC_1LF1RC_0LA---_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LF_1LA0LA_1RB0RF_0LD1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RF_1RA0RA_1LB0LF_0RD1RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_452_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RB_1RE0RE_1LA1RF_0LA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LB_1LE0LE_1RA1LF_0RA1LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
