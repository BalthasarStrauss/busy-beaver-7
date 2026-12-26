(* CTL7D_2034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_00 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0RE_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0LE_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_01 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA1LC_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA1RC_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_02 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1RB0LF_1RA0LE_0LA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1LB0RF_1LA0RE_0RA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_03 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_04 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_05 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RD1LC_---1LE_0LF0RA_1LG0LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LD1RC_---1RE_0RF0LA_1RG0RB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2034_06 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_0LC0LA_0RF1RC_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LE0RD_0RC0RA_0LF1LC_1LA0RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_07 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_0LC0LF_0RA1RF_1RE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LE0RD_0RC0RF_0LA1LF_1LE0RE_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_08 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_0LC0LF_0RA1RF_1RE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LE0RD_0RC0RF_0LA1LF_1LE0RE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_0LC0LF_1RA1RC_1LD1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LE0RD_0RC0RF_1LA1LC_1RD1RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LB1LD_0RE1RA_1RD0LF_0LE1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RB1RD_0LE1LA_1LD0RF_0RE1RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_11 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD1RC_0RF1LE_---1LF_1RA0RE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RD1LC_0LF1RE_---1RF_1LA0LE_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LE0LD_1RA1RB_0LF0LC_1LA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RE0RD_1LA1LB_0RF0RC_1RA0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_13 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LF0LD_0LE---_1LA1LE_1LB1RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RF0RD_0RE---_1RA1RE_1RB1LA_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_14 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LF0LD_1LE0RD_0LC---_1RA0LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RF0RD_1RE0LD_0RC---_1LA0RF_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_15 : ~halts (TM_from_str "1RB1RG_1LC0RC_---1LD_0LE0LA_1RF0LD_0RE0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_---1RD_0RE0RA_1LF0RD_0LE0LG_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_16 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LF1RD_0RB0RE_0LC---_1LA0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0RF1LD_0LB0LE_0RC---_1RA0RG_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_17 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA1LD_1RE0LC_1RF0LE_1LD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA1RD_1LE0RC_1LF0RE_1RD---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_18 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0RD_---1LB_1LG0RF_1RA1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LE0LD_---1RB_1RG0LF_1LA1RG_1RF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_19 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD0LD_1RE0LC_1RF0RD_1RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD0RD_1LE0RC_1LF0LD_1LA0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_20 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LE1RD_0RF0LB_1LD0LE_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RE1LD_0LF0RB_1RD0RE_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_21 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LF0LD_1RE1LF_0LD---_1RA1LC_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RF0RD_1LE1RF_0RD---_1LA1RC_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_22 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_0LF1RA_1RF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_0RF1LA_1LF0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2034_23 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_1RF1RA_1RF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_1LF1LA_1LF0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2034_24 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LC1LF_1RA---_0RF0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RC1RF_1LA---_0LF0RC_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
