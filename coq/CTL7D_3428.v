(* CTL7D_3428.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_01 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD1LA_0LB1RG_1LE1LF_1LC---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD1RA_0RB1LG_1RE1RF_1RC---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1RE1RG_1RF0RD_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1LE1LG_1LF0LD_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0RG0RE_1RF1RD_1LB1RF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0LG0LE_1LF1LD_1RB1LF_0RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LD_1RE1LA_1LG0LF_---0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RD_1LE1RA_1RG0RF_---0LG_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_05 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LE_1RB0RD_1LG1LF_0RD0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RE_1LB0LD_1RG1RF_0LD0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD0LA_1LE---_1LA1RG_0RG0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD0RA_1RE---_1RA1LG_0LG0RG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LG_0RE1LE_1LA0LE_1RD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RG_0LE1RE_1RA0RE_1LD1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_08 : ~halts (TM_from_str "1RB0LC_1LC---_1LE1RD_1RC1RE_1RF0LG_1RG0RA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RE1LD_1LC1LE_1LF0RG_1LG0LA_0RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_09 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RE1LD_1LE1LA_0LF0RF_1LC1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LE1RD_1RE1RA_0RF0LF_1RC1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_10 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE1LD_1LA1RF_0RA0LF_1LG1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE1RD_1RA1LF_0LA0RF_1RG1RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LA0RG_0RB1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_0RE0LD_1RA0LG_0LB1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_12 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF0LD_1RE0RA_0LF---_1RD1LA_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF0RD_1LE0LA_0RF---_1LD1RA_1LF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_13 : ~halts (TM_from_str "1RB0LC_1LC1LB_---0RD_1RF0LE_1LD0LD_1LG0RF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_---0LD_1LF0RE_1RD0RD_1RG0LF_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RG0LD_1LE1LA_1RC1LE_0RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LG0RD_1RE1RA_1LC1RE_0LA1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3428_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1LD_0RE1RG_---1LB_1LD1RD_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1RD_0LE1LG_---1RB_1RD1LD_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_16 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_17 : ~halts (TM_from_str "1RB0LC_1RC0RD_0RD1RF_1LE0LG_1LA0LD_0RE---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0LD1LF_1RE0RG_1RA0RD_0LE---_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_18 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LC0LF_0RD0LC_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_1RC0RF_0LD0RC_1LG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_19 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RE_---1LE_1LF0RF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RD0LE_---1RE_1RF0LF_1RG1RB_0RA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_20 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1LD_1RE0LA_0RB0RF_1LC0LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LF1RD_1LE0RA_0LB0LF_1RC0RG_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_21 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD1LC_1RE0LA_1RF0RG_0RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LD1RC_1LE0RA_1LF0LG_0LG---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_22 : ~halts (TM_from_str "1RB0LD_0LC1LG_0LE1LD_1RE0RB_0RF1LA_1LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RG_0RE1RD_1LE0LB_0LF1RA_1RG1LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_23 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RE1LD_0RB0LA_1RF0RG_1LC---_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_1LE1RD_0LB0RA_1LF0LG_1RC---_0RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3428_24 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RE_1RE1RC_0LF1LE_1RB0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LE_1LE1LC_0RF1RE_1LB0RG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
