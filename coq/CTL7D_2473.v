(* CTL7D_2473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_00 : ~halts (TM_from_str "1RB0RF_0LC1LF_1RD0LB_1RE---_1RA0RC_1LG0LC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_1LD0RB_1LE---_1LA0LC_1RG0RC_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG1RD_1LE---_1LF0LF_1RA0LE_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG1LD_1RE---_1RF0RF_1LA0RE_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_0LD0LE_1LC1RD_1LF1LE_1RG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_0RD0RE_1RC1LD_1RF1RE_1LG1RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_03 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RA_1LE1LA_1RA0LD_0RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LA_1RE1RA_1LA0RD_0LG0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_04 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE0LG_0LA1LA_1LE1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE0RG_0RA1RA_1RE1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_05 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA0LD_0LE1LD_0LB1RG_1RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA0RD_0RE1RD_0RB1LG_1LC0LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_0LC0LC_1RA1LE_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_0RC0RC_1LA1RE_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LC_0RC0RG_1RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RC_0LC0LG_1LA1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_08 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1RB1LA_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1LB1RA_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0RE1LE_0LB1LA_0LC---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0LE1RE_0RB1RA_0RC---_1RF1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_10 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LG_1RA0RF_0RE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RG_1LA0LF_0LE1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_11 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1RB_0LB1LB_1LE1RA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1LB_0RB1RB_1RE1LA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB1LD_0LE0LC_1RA0LG_1RA1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB1RD_0RE0RC_1LA0RG_1LA1LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LA0LD_1RE1LC_0RB1RG_0LC---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RA0RD_1LE1RC_0LB1LG_0RC---_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2473_14 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RD1LA_0RG0RE_1LB1RB_---0LB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1LD1RA_0LG0LE_1RB1LB_---0RB_0LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_15 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RD1LB_0LE0LD_1RE0RF_1RA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0LD1RB_0RE0RD_1LE0LF_1LA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_16 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RG_1LB0LB_1RA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LG_1RB0RB_1LA0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_17 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RD_1LE1RA_1LB---_1LG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD1LD_1RE1LA_1RB---_1RG0RB_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_18 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_1LB1LE_1RC1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_1RB1RE_1LC1RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_19 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LD_1RE1LC_0RB1RA_1LD0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0RD_1LE1RC_0LB1LA_1RD0LG_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_20 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1LC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1RC1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_21 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD0RB_1LE0LC_1RF0LD_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD0LB_1RE0RC_1LF0RD_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_22 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1LF_1RE0LC_1RC1RA_1RE1LC_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0RD1RF_1LE0RC_1LC1LA_1LE1RC_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_23 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RA_1LE0LB_0LF1LD_1LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_0LD0LA_1RE0RB_0RF1RD_1RG---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2473_24 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LE_0RE0LA_1RA1LF_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0RE_0LE0RA_1LA1RF_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
