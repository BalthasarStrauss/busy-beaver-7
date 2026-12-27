(* CTL7D_3118.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3118) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3118_00 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD0LD_1LE1RG_1RA1LF_0RC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LB_1LD0RD_1RE1LG_1LA1RF_0LC0RE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_01 : ~halts (TM_from_str "1RB0RD_0LC---_1LD0RC_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1RD0LC_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_02 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RG1LD_0LE0LF_1RA1LB_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LG1RD_0RE0RF_1LA1RB_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3118_03 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_04 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD---_1LE0LF_1RD0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD---_1RE0RF_1LD0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_05 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LA0RC_1RA0LE_1LD0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1RA0LC_1LA0RE_1RD0RF_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_06 : ~halts (TM_from_str "1RB0RD_1LC0LG_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RE0LD_1RA0LG_0RF0LG_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LE0RD_1LA0RG_0LF0RG_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_08 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LE1LA_1LC1RA_0RE0LF_0LA0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RE1RA_1RC1LA_0LE0RF_0RA0RG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA1LD_0LC0LF_1LC0RG_0RE---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA1RD_0RC0RF_1RC0LG_0LE---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1RG_0LG0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1LG_0RG0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0LF_0LC0LB_0RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0RF_0RC0RB_0LC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_12 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LD_1LE1RA_1LB0RE_0LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD0RD_1RE1LA_1RB0LE_0RG0RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_13 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD0LB_1RE0LC_0LA0RF_0RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD0RB_1LE0RC_0RA0LF_0LB0RC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_14 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD0LB_0RE0LC_1RF0LC_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_0RD0RB_0LE0RC_1LF0RC_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_15 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF1RG_1LD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF1LG_1RD1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_16 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LE_1RA0LC_1LA1LC_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RE_1LA0RC_1RA1RC_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_17 : ~halts (TM_from_str "1RB0RD_1RC0RF_1RD1LE_0LC0RB_0LF0LD_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1LD1RE_0RC0LB_0RF0RD_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_18 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LF_0RA0LE_1RD0LD_0LE1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0RF_0LA0RE_1LD0RD_0RE1RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_19 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RD1LD_1RA0RA_0LF0RA_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_0LD1RD_1LA0LA_0RF0LA_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_20 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RC1RD_1LE0RF_---1LB_1RG0RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LC1LD_1RE0LF_---1RB_1LG0LG_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_21 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LE1LD_0LC1LB_1RF---_1RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RE1RD_0RC1RB_1LF---_1LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3118_22 : ~halts (TM_from_str "1RB0RE_0LC0LE_---1LD_0LE1LD_1RF0LF_1RG1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_---1RD_0RE1RD_1LF0RF_1LG1RB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3118_23 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LB_0RD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RB_0LD0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3118_24 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RF_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LF_0LD0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
