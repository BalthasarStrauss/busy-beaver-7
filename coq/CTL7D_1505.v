(* CTL7D_1505.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1505) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1505_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_0RF0RE_1LB1RB_---0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_0LF0LE_1RB1LB_---0LG_1RA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RD1LA_0RF1RE_1RF---_0LA1RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LD1RA_0LF1LE_1LF---_0RA1LG_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RD1LA_1RG0RE_1RF---_1RA0LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LD1RA_1LG0LE_1LF---_1LA0RA_0LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1RB1LC_1RG0RF_1LC1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1LB1RC_1LG0LF_1RC1LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RC_1LA0RB_0RF0RG_1LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LC_1RA0LB_0LF0LG_1RC1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LE1LF_0RF0RC_1LB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RE1RF_0LF0LC_1RB0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG1LD_1LE0LF_1LA0RE_0LG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LG1RD_1RE0RF_1RA0LE_0RG0RA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0LB_1RE0LA_1RC0RF_1RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0RB_1LE0RA_1LC0LF_1LD0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RA_0LE0RE_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LA_0RE0LE_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE0LD_1LB1LF_1LA1LG_0RA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE0RD_1RB1RF_1RA1RG_0LA0LF_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LB0LD_0LF1RE_0RD1RA_1LG---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RB0RD_0RF1LE_0LD1LA_1RG---_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RC_0RD0LF_0LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RE0LC_0LD0RF_0RG1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_---0LE_1LA0LF_1LE1LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_---0RE_1RA0RF_1RE1RG_1RF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1505_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_1RB0RA_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LF_1LB0LA_1LG---_0LC0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LE_0LA1LD_0LA0RF_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RE_0RA1RD_0RA0LF_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_0LA0LE_0RC1RF_0LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_0RA0RE_0LC1LF_0RG0LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_0RF1LA_0LA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_0LF1RA_0RA0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD0RC_1LD0LE_0LF1LE_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_0RD0LC_1RD0RE_0RF1RE_1LG---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_19 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LB_1LC0RE_0LF1RG_0LE---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RB_1RC0LE_0RF1LG_0RE---_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0LE0RA_1RF0LA_0LD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_0RE0LA_1LF0RA_0RD0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LE_1LB---_1LA1LE_0RA0RG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0RE_1RB---_1RA1RE_0LA0LG_1RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_22 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1RC1LE_1LA0LD_---1LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LG_1LC1RE_1RA0RD_---1RG_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_23 : ~halts (TM_from_str "1RB0LD_0LC0LB_1LD1RC_1LF1LE_1LA0RD_1RF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_1RD1LC_1RF1RE_1RA0LD_1LF0LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1505_24 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE0RD_1RC0LF_1LA0LE_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LD_1RE0LD_1LC0RF_1RA0RE_1LG1RG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
