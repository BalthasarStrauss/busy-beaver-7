(* CTL7D_4272.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4272) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LA_0RB1LA_1RF1RB_1RB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RA_0LB1RA_1LF1LB_1LB1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LA_1LA0RE_1LC1RA_0RE0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RA_1RA0LE_1RC1LA_0LE0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_02 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD1LA_1LE0RA_1LF1LD_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD1RA_1RE0LA_1RF1RD_1RA1RG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_03 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LD1LC_1RE1LB_1RF---_0RG0RA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0RD1RC_1LE1RB_1LF---_0LG0LA_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_04 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RE_0RE0LA_1RF0LG_1LD1RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LE_0LE0RA_1LF0RG_1RD1LE_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_05 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RE_1LA0LA_1RF---_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LE_1RA0RA_1LF---_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RD_0LE0RG_1LA0RC_1RC---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LD_0RE0LG_1RA0LC_1LC---_1RB1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_07 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_---1RF_1LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_---1LF_1RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_08 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LE_1LA0RB_1RB0LF_1LG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RE_1RA0LB_1LB0RF_1RG0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_09 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LG_1LA1RD_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1LD_0LE1RG_1RA1LD_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_0RE0LA_1LF1RC_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_0LE0RA_1RF1LC_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_11 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RA_1LE0LA_1LA0LD_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LA_1RE0RA_1RA0RD_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_12 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0RA_0RC1LE_1LF1RC_0LA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE0LA_0LC1RE_1RF1LC_0RA1RG_1RF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_13 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LB_1RA1RE_0RC0RG_0LB1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RB_1LA1LE_0LC0LG_0RB1RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4272_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1RB1LG_---1RF_1RB0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1LB1RG_---1LF_1LB0LD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_15 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_1LA1RC_1RB0RF_0RD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_1RA1LC_1LB0LF_0LD0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_16 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RA_1LG0LE_0RB1LA_1LA---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LA_1RG0RE_0LB1RA_1RA---_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_17 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RA0LB_0LE0LC_1RF0RC_1RE1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_0LA0RB_0RE0RC_1LF0LC_1LE1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_18 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RD0LB_1RA0RE_1RF---_0RC1RD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_1LD0RB_1LA0LE_1LF---_0LC1LD_0RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_19 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RA1LA_1RG1RE_0RF---_0RD0LG_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1LA1RA_1LG1LE_0LF---_0LD0RG_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4272_20 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RG1RD_1LE1LA_1RA1RE_0RC---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LG1LD_1RE1RA_1LA1LE_0LC---_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_21 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1RE0LA_1RF1LG_0LF1RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LG_1LE0RA_1LF1RG_0RF1LB_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_22 : ~halts (TM_from_str "1RB0LD_1RC0LD_1RD1RG_1RE1LD_0LF0RA_1RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1LD1LG_1LE1RD_0RF0LA_1LA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LF_1LA1LE_0LC1LG_1LE0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RF_1RA1RE_0RC1RG_1RE0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4272_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1LA1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1RA1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
