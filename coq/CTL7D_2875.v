(* CTL7D_2875.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2875) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RE0LD_1RE0LF_1LA1RG_1RE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LE0RD_1LE0RF_1RA1LG_1LE0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_0RE0LC_0LF---_1LA1RB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LF0RD_0LE0RC_0RF---_1RA1LB_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2875_03 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RG_1LF1LG_0RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LG_1RF1RG_0LA---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_04 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA0LD_0LE0LC_1RF0LG_0RA---_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA0RD_0RE0RC_1LF0RG_0LA---_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE1LG_1LF0LC_0RA0LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_1RE1RG_1RF0RC_0LA0RC_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2875_06 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE1LD_1LC1LG_0LF---_1RF0RA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RE1RD_1RC1RG_0RF---_1LF0LA_1RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_07 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RG_0LF0LE_0RB0LD_1RF0RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LG_0RF0RE_0LB0RD_1LF0LA_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_08 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RB_---1LE_0RE0LF_1LG1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LB_---1RE_0LE0RF_1RG1RE_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_09 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0LE0LD_1LF1RA_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0RE0RD_1RF1LA_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1RF1LE_0RA0LC_0LE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1LF1RE_0LA0RC_0RE1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_11 : ~halts (TM_from_str "1RB1RB_0LC1RC_1RG0RD_1LE---_1LF1LF_0RG0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LC_1LG0LD_1RE---_1RF1RF_0LG0RE_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_12 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RB1LD_1LC0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LE_1LB1RD_1RC0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_13 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RF_1LE1RE_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LF_1RE1LE_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RA0LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_15 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0RE0LG_1RA1RB_---1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0LE0RG_1LA1LB_---1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_16 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RF0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_17 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LG0LD_1LE0LB_1RF1LE_1LB0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1RC_1RG0RD_1RE0RB_1LF1RE_1RB0LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_18 : ~halts (TM_from_str "1RB1RB_1LC0LA_---0LD_1LE1LB_1RF0LE_1RF0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RA_---0RD_1RE1RB_1LF0RE_1LF0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_19 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE0LF_0RA1RE_0LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE0RF_0LA1LE_0RC1RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_20 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_21 : ~halts (TM_from_str "1RB1RC_0LC---_1LG1LD_0LE0LD_1RE1RF_1LC0RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG1RD_0RE0RD_1LE1LF_1RC0LF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_22 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1RF---_0RA1LG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1LF---_0LA1RG_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_23 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD1LC_1RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD1RC_1LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2875_24 : ~halts (TM_from_str "1RB1RC_0RC1LE_1LD0RA_1LB1LG_0LD0LF_1RB0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1RD0LA_1RB1RG_0RD0RF_1LB0RB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
