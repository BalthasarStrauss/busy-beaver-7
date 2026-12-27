(* CTL7D_3997.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3997) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_00 : ~halts (TM_from_str "1RB0RA_0LC1LF_---1RD_1LE1RG_0LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_---1LD_1RE1LG_0RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_01 : ~halts (TM_from_str "1RB0RA_0LC1RE_0LE0LD_1LB1LF_1RA1RE_0LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_0RE0RD_1RB1RF_1LA1LE_0RG1RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_02 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RF_0LE0RA_1LG1LF_1LE1RC_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LF_0RE0LA_1RG1RF_1RE1LC_0LC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_03 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1RE1LC_1LF0LB_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LG_1LE1RC_1RF0RB_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_04 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD0RB_0LE1RF_1RF1LC_1LB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD0LB_0RE1LF_1LF1RC_1RB---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_05 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0RF_0LE---_1LG1LF_1LC0LE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD0LF_0RE---_1RG1RF_1RC0RE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_06 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RE0LD_0LB0LF_1LE0RF_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_1LE0RD_0RB0RF_1RE0LF_0LC1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LB_1RA0LF_0LG---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0RE0RB_1LA0RF_0RG---_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_0LE0LA_0RF0LF_1LG---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_0RE0RA_0LF0RF_1RG---_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_0LE1LD_0LF0LC_1RG1LA_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_---0RD_0RE1RD_0RF0RC_1LG1RA_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0RD_0LE1LD_1LF---_0LB0LC_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0LD_0RE1RD_1RF---_0RB0RC_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LD_1RA0LC_0RD0RF_1LG1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RD_1LA0RC_0LD0LF_1RG1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3997_12 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LC1RD_---0RE_1RF1RG_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RC1LD_---0LE_1LF1LG_1RG1RF_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_13 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RE0LD_0RC1LB_1RA1RF_0RG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_1LE0RD_0LC1RB_1LA1LF_0LG---_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_14 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LE1LD_1LC1RA_1RF0LA_1RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_1RE1RD_1RC1LA_1LF0RA_1LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_15 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LG_0RE0RB_1RF---_1LG0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RG_0LE0LB_1LF---_1RG0RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_16 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LA0LD_1RE0LE_0RF0LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_0RA0RD_1LE0RE_0LF0RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_17 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA0RD_0RE1LE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA0LD_0LE1RE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_18 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF1LD_1RE0LC_1RD0RA_1LG---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RF1RD_1LE0RC_1LD0LA_1RG---_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_19 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3997_20 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LF0LD_1RE1LD_1RA0LG_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RF0RD_1LE1RD_1LA0RG_1LG1RF_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0RF1LG_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0LF1RG_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LC_1RA0LC_1RF0LE_1RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RC_1LA0RC_1LF0RE_1LG---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1LD_1RB1LF_0RG1RA_0LA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1RD_1LB1RF_0LG1LA_0RA0LD_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3997_24 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LC_1LA1LD_1RG0RF_1RE1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RC_1RA1RD_1LG0LF_1LE1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
