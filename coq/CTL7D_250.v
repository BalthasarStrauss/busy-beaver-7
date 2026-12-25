(* CTL7D_250.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 250) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1LD_1LA1RG_---1RF_0LC1LF_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1RD_1RA1LG_---1LF_0RC1RF_0LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_250_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RE_0RG0LA_0RF---_0LD1RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD1LE_0LG0RA_0LF---_0RD1LD_1LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE0RG_1RF---_1LG0LA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE0LG_1LF---_1RG0RA_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_03 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE0RG_1RF---_1LG0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE0LG_1LF---_1RG0RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_04 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE1RB_1RF---_1LG0LA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE1LB_1LF---_1RG0RA_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_05 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE1RB_1RF---_1LG0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE1LB_1LF---_1RG0RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_06 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE1RB_1RF---_1LG0LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE1LB_1LF---_1RG0RA_1LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_07 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RD_1RE1RB_1RF---_1LG0LA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LD_1LE1LB_1LF---_1RG0RA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_08 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_09 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_10 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_11 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_0RF0LE_1LB0LD_1LA---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_0LF0RE_1RB0RD_1RA---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_12 : ~halts (TM_from_str "1RB0LB_1RC1RB_1RD1LE_1LC0RE_1RG0LF_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1LD1RE_1RC0LE_1LG0RF_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_13 : ~halts (TM_from_str "1RB0LB_1RC1RC_1LD0RD_0RE1LE_1RF1LA_---1RG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LC_1RD0LD_0LE1RE_1LF1RA_---1LG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_14 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD0LF_1RC0LE_0LC0LD_0RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD0RF_1LC0RE_0RC0RD_0LF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_15 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1RG_0RE0LD_0LF1RC_1LF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD1LG_0LE0RD_0RF1LC_1RF1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_16 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1RG_0RE0LF_0LF1RC_1LF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD1LG_0LE0RF_0RF1LC_1RF1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_17 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RG_1LA0LD_0RF0RB_1RE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LG_1RA0RD_0LF0LB_1LE1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_18 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0RG_1LA0LD_1RF0RB_1LE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0LG_1RA0RD_1LF0LB_1RE0RG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_250_19 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RA_0RA0LE_0LD1LD_0RG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LA_0LA0RE_0RD1RD_0LG---_1RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_20 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RE_0LG0LC_1RA0RD_0RC---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LE_0RG0RC_1LA0LD_0LC---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_21 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LE_0RB0LA_---1LF_1LF1LC_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0RE_0LB0RA_---1RF_1RF1RC_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_22 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE0LA_1RF1LC_0RC1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD0LG_1RE0RA_1LF1RC_0LC1LF_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_23 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0LB_1RE1RF_1LB0RC_1LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD0RB_1LE1LF_1RB0LC_1RC0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_250_24 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0RF_1LB1LG_1RF0LD_1RC---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD0LF_1RB1RG_1LF0RD_1LC---_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
