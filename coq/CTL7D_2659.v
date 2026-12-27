(* CTL7D_2659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_0LD1RA_1RE1LD_1LF0LG_---1LE_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_0RD1LA_1LE1RD_1RF0RG_---1RE_0LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_01 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RD_0LE0LE_1RF0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LD_0RE0RE_1LF0RF_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_02 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RB0RD_1LA1RF_1RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LB0LD_1RA1LF_1LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LG0RD_1LE0RA_0LF---_1LC0LE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1RG0LD_1RE0LA_0RF---_1RC0RE_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1LD_1RA0LE_0LF1LA_0RD1RG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1RD_1LA0RE_0RF1RA_0LD1LG_1RE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LB1RC_---1LE_1LF0LB_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_1RB1LC_---1RE_1RF0RB_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_06 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LC_0LF0RG_1RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RC_0RF0LG_1LA0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_07 : ~halts (TM_from_str "1RB1RC_1LC---_1LF1RD_1RA1RE_0RF1LA_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF1LD_1LA1LE_0LF1RA_1LC0RG_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0RD_1LC1LE_1LF0LF_1RA0LE_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG0LD_1RC1RE_1RF0RF_1LA0RE_0LF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RB1LG_1LB0RF_1RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LB1RG_1RB0LF_1LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2659_10 : ~halts (TM_from_str "1RB1RC_1LC1LB_0LD0LB_1LE0RE_1RF1LG_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_0RD0RB_1RE0LE_1LF1RG_1LA0LF_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE1RD_1RA0RC_0LF1LF_0LD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE1LD_1LA0LC_0RF1RF_0RD0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2659_12 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RB0RD_---1RE_1LF0LF_1LC1LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LB0LD_---1LE_1RF0RF_1RC1RE_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_13 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0RE_1LE1RF_1LB0LB_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0LE_1RE1LF_1RB0RB_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_14 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RB_0LF1LE_0LA0LD_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LB_0RF1RE_0RA0RD_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_15 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LD_1LE1LF_0RG1LA_0LE0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RD_1RE1RF_0LG1RA_0RE0RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_16 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_17 : ~halts (TM_from_str "1RB1RC_1RC1RC_0RD1RG_1LD1LE_0RA0LF_1LE0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LC_0LD1LG_1RD1RE_0LA0RF_1RE0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_18 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RE0LD_0RB---_1LF0LG_0RG0LE_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LE0RD_0LB---_1RF0RG_0LG0RE_1RE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_19 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0RF_1LE0RE_1RF0LE_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD0LF_1RE0LE_1LF0RE_1LA1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_20 : ~halts (TM_from_str "1RB1RD_0RC1LF_1RD---_0RE1RF_1LF0RE_1LG0RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1LD---_0LE1LF_1RF0LE_1RG0LA_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_21 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1LE_0LE0LC_1RA1LD_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD1RE_0RE0RC_1LA1RD_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_22 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1LB_0RE0LC_1RG1RF_0RA0RD_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD1RB_0LE0RC_1LG1LF_0LA0LD_0LF0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_23 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD0LC_1RE0RG_0RA1LF_0LB0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD0RC_1LE0LG_0LA1RF_0RB0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2659_24 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LA1RA_1LB0RG_---0LF_1LD1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RA1LA_1RB0LG_---0RF_1RD1RF_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
