(* CTL7D_3499.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_1RE0LA_0LF0LB_1RE1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_1LE0RA_0RF0RB_1LE1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_01 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1LD_0LE1LD_1RC0LG_1LE0RD_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_0LF1RD_0RE1RD_1LC0RG_1RE0LD_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RC1LA_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RE1RA_0LC1RA_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_03 : ~halts (TM_from_str "1RB0LE_0LC1LG_0RF1LD_0LE0LF_1RC---_0RA1RG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_0LF1RD_0RE0RF_1LC---_0LA1LG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_04 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RA1LD_1LC1LE_1LF0RC_0RF1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LA_0LA1RD_1RC1RE_1RF0LC_0LF1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RG_1RF0LD_1LD1RA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LG_1LF0RD_1RD1LA_0RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LG_1LE0RE_1LA0LF_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RG_1RE0LE_1RA0RF_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LD_1LE1LG_1LF0RA_0LB1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RD_1RE1RG_1RF0LA_0RB1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_1LE1LA_0LF1LE_0RA1LD_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD---_1RE1RA_0RF1RE_0LA1RD_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LE1LA_0LF1LE_0RA1LD_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RE1RA_0RF1RE_0LA1RD_0RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3499_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD1LD_1LE1RB_0LF1RC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0LD1RD_1RE1LB_0RF1LC_1RA0RG_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RE_1LE0RA_1LG1LF_1RD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LE_1RE0LA_1RG1RF_1LD1RA_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1RD_1LA0RC_0LA0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1LD_1RA0LC_0RA0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_13 : ~halts (TM_from_str "1RB0LE_1LC0LG_0RA0LD_1RE0LC_1RF0RB_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_0LA0RD_1LE0RC_1LF0LB_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_14 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RE0RD_1LE1RC_1LF0LB_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LE0LD_1RE1LC_1RF0RB_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_15 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA1RF_1LA0LA_1RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA1LF_1RA0RA_1LG---_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_16 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE0LD_0RC1RB_1LF---_0RG0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RE0RD_0LC1LB_1RF---_0LG0RG_0RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_17 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1RD_1LA1LB_1RG0LF_1LE0LD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_---1LD_1RA1RB_1LG0RF_1RE0RD_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_18 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LD_1RA0LG_0RC1RF_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RD_1LA0RG_0LC1LF_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_19 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_1RA0LG_---1RC_0RA0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1RD_1LA0RG_---1LC_0LA0RD_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_20 : ~halts (TM_from_str "1RB0LE_1LC1LD_0LD0LC_0LE0RG_1RE0RF_1RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0RD0RC_0RE0LG_1LE0LF_1LA---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_21 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD0LC_0LE0LG_1RE0RF_1RA---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0RD0RC_0RE0RG_1LE0LF_1LA---_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_22 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD1LC_---0RA_1RF1LE_1RG0RB_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD1RC_---0LA_1LF1RE_1LG0LB_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3499_23 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_0LF1RC_0LF0LG_1RA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_0RF1LC_0RF0RG_1LA1RC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3499_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_0LF0RE_0LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_0RF0LE_0RA1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
