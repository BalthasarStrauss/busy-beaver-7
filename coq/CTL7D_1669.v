(* CTL7D_1669.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1669) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_00 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1RE0LC_1LC1RF_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1LE0RC_1RC1LF_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_01 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD0LD_1RA1LC_0RG1RF_0RA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD0RD_1LA1RC_0LG1LF_0LA1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_02 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_0RA0LG_1RF0RG_1LA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LE_0RD1RC_0LA0RG_1LF0LG_1RA---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_03 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RB1LD_1LC0LC_0RG1RF_0RB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LE_1LB1RD_1RC0RC_0LG1LF_0LB1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LC_0LE0LC_1RG0LF_0LD1LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RC_0RE0RC_1LG0RF_0RD1RE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD0RE_0RA1LF_1LF1RA_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD0LE_0LA1RF_1RF1LA_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD0LG_1LE0RA_0LF1RC_1LC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD0RG_1RE0LA_0RF1LC_1RC0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LC1RD_1LE---_0RA0LF_1RG1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RC1LD_1RE---_0LA0RF_1LG1RG_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LE0LD_1RF1LC_1RE---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RE0RD_1LF1RC_1LE---_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_09 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD0RA_0LE0LG_1LF0RD_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1LD0LA_0RE0RG_1RF0LD_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_10 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RA_0LE---_1RG0LF_1LE0RC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LA_0RE---_1LG0RF_1RE0LC_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_11 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LG_1RD0RA_1LF1RF_---0LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RG_1LD0LA_1RF1LF_---0RD_0LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_12 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LG_0RA0LF_1RC0RE_1LC---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RG_0LA0RF_1LC0LE_1RC---_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1RE0LF_1RG0RD_1LD0LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LA1RD_1LE0RF_1LG0LD_1RD0RD_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_1LE1RF_1LC0RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_1RE1LF_1RC0LA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_15 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_16 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0RD_1LB1LD_---1RF_1RB0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0LD_1RB1RD_---1LF_1LB0LG_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_17 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD1LB_1RA0LA_1RF0RA_0RD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD1RB_1LA0RA_1LF0LA_0LD0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_18 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RG0LD_1RA1LD_1LC0RF_0LD1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LG0RD_1LA1RD_1RC0LF_0RD1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_19 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA1RD_1RA1LE_0RG1LB_1RE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA1LD_1LA1RE_0LG1RB_1LE1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RG1LD_0LE0LC_1RA0RA_1LE1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LG1RD_0RE0RC_1LA0LA_1RE1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_21 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC0LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC0RG_0LD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RG_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1669_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LA0LA_1LB0RE_0LB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RA0RA_1RB0LE_0RB1RG_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1669_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LA0RB_---1RF_1LE0RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RA0LB_---1LF_1RE0LC_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
