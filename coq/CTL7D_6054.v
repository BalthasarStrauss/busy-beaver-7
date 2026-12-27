(* CTL7D_6054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6054) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1LE0LD_0RB0LA_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LF_1RE0RD_0LB0RA_0RA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6054_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LE---_1LG0LA_1LD0LA_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0LF_1RE---_1RG0RA_1RD0RA_1RA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LB_1LA1LF_0LE0RA_1LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1RB_1RA1RF_0RE0LA_1RG0RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_03 : ~halts (TM_from_str "1RB1LF_0LC1RA_0RE1RD_1RE1RA_1LA0RD_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_0LE1LD_1LE1LA_1RA0LD_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_04 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LD_1LE1LG_0LE1RA_0RB0RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RD_1RE1RG_0RE1LA_0LB0LF_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_1RE---_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LB_1LE---_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1RC_1LE0LF_1LD0RC_1LA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1LC_1RE0RF_1RD0LC_1RA0LD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_07 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0LC_1LE---_0LE1RA_1LA0RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0RC_1RE---_0RE1LA_1RA0LG_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0RB0LG_0LE1RA_0RD0RF_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0LB0RG_0RE1LA_0LD0LF_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_09 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RB_0LE0LA_---1RC_0RE0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LB_0RE0RA_---1LC_0LE0RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LE0RD_1LB1RD_1LA1RC_0LG0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RE0LD_1RB1LD_1RA1LC_0RG0RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RD0LD_1LE0RE_1LA0LG_1RG---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LD0RD_1RE0LE_1RA0RG_1LG---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_0LG1RE_1RD0LF_0RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_0RG1LE_1LD0RF_0LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RA0LD_0RD1RE_1LA0RF_1LG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LA0RD_0LD1LE_1RA0LF_1RG0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_14 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_0RB1LG_1LA0RE_0LC1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0RD_0LB1RG_1RA0LE_0RC1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_15 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LF_1LE1LD_1RA0LG_0LD1RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RF_1RE1RD_1LA0RG_0RD1LE_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_---0LC_1LA0LB_0RG1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LE_---0RC_1RA0RB_0LG1RC_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_17 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD1RB_1LE0LD_0LA1LG_---1LD_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0LD1LB_1RE0RD_0RA1RG_---1RD_0LG0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_18 : ~halts (TM_from_str "1RB1LF_1RC1RA_0LD0RB_1LA1RE_0RC1RB_---0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0RD0LB_1RA1LE_0LC1LB_---0RG_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_19 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0LD1RB_1RF0RC_0RB0LA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0RD1LB_1LF0LC_0LB0RA_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_20 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD1RE_1LB0LG_0LB1RF_1LA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD1LE_1RB0RG_0RB1LF_1RA1LC_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_21 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1RE0LF_1LB0LE_0LA1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LB_1LE0RF_1RB0RE_0RA1RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_22 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RF_0LE---_1RA1LF_0LA1LB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LF_0RE---_1LA1RF_0RA1RB_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_23 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE1RD_0LF0RB_1LC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE1LD_0RF0LB_1RC---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6054_24 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RB_0LE1RC_---1RF_1LA1LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LB_0RE1LC_---1LF_1RA1RF_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
