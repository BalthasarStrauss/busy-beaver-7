(* CTL7D_2911.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2911) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1RE0LA_1LF1LC_1LG0RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1LE0RA_1RF1RC_1RG0LG_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_0LE0LG_1LF1LF_0LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA0RD_0RE0RG_1RF1RF_0RC1LA_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_0RF0RG_1LD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_0LF0LG_1RD0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1LA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1RA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_1RF1RG_0LE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_1LF1LG_0RE1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1LE1LG_1LF1LE_1RA0LE_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1RE1RG_1RF1RE_1LA0RE_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_1LA0LA_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_1RA0RA_1LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC0LC_1LA0RC_0RG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_1RC0RC_1RA0LC_0LG---_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LE0LD_0LB1LF_0LF0LG_1RA---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RE0RD_0RB1RF_0RF0RG_1LA---_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_10 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LG_1RF1RA_1LD1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RA0RC_1LE1RG_1LF1LA_1RD1RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_11 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_12 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD1RG_1RF0LE_1RD0LD_1LB0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1RD1LG_1LF0RE_1LD0RD_1RB0LB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_13 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RG_1LE1RG_1LB1RF_---0RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LG_1RE1LG_1RB1LF_---0LD_1LE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_14 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LC_1RE1LE_---1LF_1LG0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RC_1LE1RE_---1RF_1RG0RF_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_15 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1RF1LE_0LD0LE_0RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_1LF1RE_0RD0RE_0LG1LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2911_16 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_1LA0LE_1LE0LD_1RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LA_1RA0RE_1RE0RD_1LD0LG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2911_17 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_1LA0LE_1LE0LD_1RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LA_1RA0RE_1RE0RD_1LD1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_18 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LB_---0LE_1LF1LE_0RA1LC_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1RB_---0RE_1RF1RE_0LA1RC_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_19 : ~halts (TM_from_str "1RB1RA_1RC1LD_1RD1LC_1RE0LD_0LB0RF_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1LD1RC_1LE0RD_0RB0LF_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2911_20 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD0LD_1LA1LC_0RF0LD_---1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD0RD_1RA1RC_0LF0RD_---1RG_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_21 : ~halts (TM_from_str "1RB1RB_0LC1LE_---1LD_1LE0LA_1LF0RG_1RG0LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1RE_---1RD_1RE0RA_1RF0LG_1LG0RB_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_22 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA1RG_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_23 : ~halts (TM_from_str "1RB1RB_0RC0LG_0LD1RD_1RE0RG_1LF0RF_---1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RG_0RD1LD_1LE0LG_1RF0LF_---1RB_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2911_24 : ~halts (TM_from_str "1RB1RB_0RC1LC_1LD1RF_1LE0LE_1RB0LD_---1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RC_1RD1LF_1RE0RE_1LB0RD_---1LG_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
