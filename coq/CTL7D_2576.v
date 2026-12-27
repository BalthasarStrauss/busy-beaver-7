(* CTL7D_2576.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2576) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_00 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_1LG1LE_1RF1LE_0LD0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_1RG1RE_1LF1RE_0RD0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RB_0RF1LE_1LD0LE_---1RG_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LB_0LF1RE_1RD0RE_---1LG_1LG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LD1RD_0RA1LE_---1LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0RD1LD_0LA1RE_---1RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1LB0LA_0RF0RD_0LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1RB0RA_0LF0LD_0RB1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LA_1LE0RC_---1LF_1LB1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0RA_1RE0LC_---1RF_1RB1RE_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2576_05 : ~halts (TM_from_str "1RB1LB_1LA1RC_---0RD_1LA1RE_1RF0LG_0RA0RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_---0LD_1RA1LE_1LF0RG_0LA0LF_1RE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_06 : ~halts (TM_from_str "1RB1LB_1LC---_1LF0LD_0RE1LF_0RA0RG_1LD0LC_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1RF0RD_0LE1RF_0LA0LG_1RD0RC_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_07 : ~halts (TM_from_str "1RB1LB_1LC---_1RD1LD_0RA1RE_0RD0RF_1LB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LD1RD_0LA1LE_0LD0LF_1RB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_08 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LF1RD_0RB1LE_---1RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RF1LD_0LB1RE_---1LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_09 : ~halts (TM_from_str "1RB1LB_1LC0RG_---0LD_1RE1LD_0RF1LC_1RA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_---0RD_1LE1RD_0LF1RC_1LA0RF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_10 : ~halts (TM_from_str "1RB1LB_1LC1LB_0LD0LC_1RD0RE_1RA1RF_---1RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RB_0RD0RC_1LD0LE_1LA1LF_---1LG_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_11 : ~halts (TM_from_str "1RB1LB_1LC1LD_---0RB_0LE1RA_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_---0LB_0RE1LA_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_12 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RD0LB_1RB1RE_1LB0RF_1RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_0LD0RB_1LB1LE_1RB0LF_1LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_13 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0LC_---1LE_0RF0RA_1RF0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0RC_---1RE_0LF0LA_1LF0LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2576_14 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LD0RA_0RE0LB_0LA0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RD0LA_0LE0RB_0RA0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_15 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1RB0RF_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1LB0LF_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_16 : ~halts (TM_from_str "1RB1LB_1RC0LE_0LD0RA_---1RE_1LF0LG_1LB1LF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0RD0LA_---1LE_1RF0RG_1RB1RF_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_17 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1RC1LE_1LB0LD_---0LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1LC1RE_1RB0RD_---0RG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_18 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD---_1LA0RE_1LF1RB_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD---_1RA0LE_1RF1LB_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_19 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG0RF_1LE1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG0LF_1RE1RD_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_20 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1LE0LE_1RF1LE_1RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1RE0RE_1LF1RE_1LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_21 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0RD_1RE0LE_1RF1LG_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD0LD_1LE0RE_1LF1RG_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_22 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_0RD1LA_1RF1RG_1LA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_0LD1RA_1LF1LG_1RA0RD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_23 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1LB_1RE1LG_0RB1RB_1RC0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD1RB_1LE1RG_0LB1LB_1LC0RD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2576_24 : ~halts (TM_from_str "1RB1LC_0LA1LD_0RB0RD_1RE0LE_1RG1LF_---0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_0LB0LD_1LE0RE_1LG1RF_---0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
