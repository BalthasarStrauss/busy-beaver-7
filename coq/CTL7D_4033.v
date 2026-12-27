(* CTL7D_4033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4033) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LB1RD_1LE0RB_0LF1LD_0LA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RB1LD_1RE0LB_0RF1RD_0RA0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LE_1LE1RA_1RD0LF_1LD1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RE_1RE1LA_1LD0RF_1RD1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_02 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1RD_1LA0RC_0LA0LF_1LE1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1LD_1RA0LC_0RA0RF_1RE1LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_03 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LA0RD_1RC0RC_1LF0RD_1LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RA0LD_1LC0LC_1RF0LD_1RC0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_04 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LA_1RB1RE_1RF0LC_0LC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RA_1LB1LE_1LF0RC_0RC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0LA_1RD1LG_1RE1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA0RA_1LD1RG_1LE1LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RA_1RD1LG_1LB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LA_1LD1RG_1RB0LD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE0LG_1RF---_0RA0LB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE0RG_1LF---_0LA0RB_1LC0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_1RA1LD_---0LF_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_1LA1RD_---0RF_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4033_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE1LD_0LC1LB_1RF1RA_---0RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE1RD_0RC1RB_1LF1LA_---0LE_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_11 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA1LC_0RE1RD_1RF0LG_0RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1RA1RC_0LE1LD_1LF0RG_0LA---_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1LA_1RA1LA_1RC1RF_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD1RA_1LA1RA_1LC1LF_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1LD_1RA0LC_---0RA_1LD0LG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RF1RD_1LA0RC_---0LA_1RD0RG_1RA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_0LF0LA_1LG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_0RF0RA_1RG1RB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_15 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1RD_1RB1LE_0LA1LD_1RG0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1LD_1LB1RE_0RA1RD_1LG0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_16 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RB0LD_0RE0LE_0LB0LD_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LB0RD_0LE0RE_0RB0RD_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RG_1LE0RE_1LA0LF_1LD1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LG_1RE0LE_1RA0RF_1RD1RE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA1RB_0LA0LF_1RG1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA1LB_0RA0RF_1LG1RE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA1RG_0LA0LF_1RF1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA1LG_0RA0RF_1LF1RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LG_1LB---_1LF1LA_1RG1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RG_1RB---_1RF1RA_1LG1RE_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4033_21 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RE_1LE1LF_1RD0LD_1LG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LE_1RE1RF_1LD0RD_1RG1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_22 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RF_1LA0RB_1LD0LF_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LF_1RA0LB_1RD0RF_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_23 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_0RE0RA_0LF0RG_1RG1LF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_0LE0LA_0RF0LG_1LG1RF_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4033_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RB_1LE0RG_1LA0LD_1RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LB_1RE0LG_1RA0RD_1LA0LE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
