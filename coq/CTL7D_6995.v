(* CTL7D_6995.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6995) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0LF_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0RF_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_01 : ~halts (TM_from_str "1RB1LB_1RC0RA_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_02 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RF_1LD1LE_1RB0RA_---0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LF_1RD1RE_1LB0LA_---0LG_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_03 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RG1LD_1LE0RG_1RB---_1LF0RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LG1RD_1RE0LG_1LB---_1RF0LB_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_04 : ~halts (TM_from_str "1RB1LC_1LA---_1RC0RD_0RE1LE_0LA1RF_1RE1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LC0LD_0LE1RE_0RA1LF_1LE1LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1LF1RE_1LE0RD_0LF1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD---_1RF1LE_1RE0LD_0RF1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1RG_1LA0LE_1RC1LA_0RC---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1LG_1RA0RE_1LC1RA_0LC---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LD_0LE0RE_1LA0LF_1LD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RD_0RE0LE_1RA0RF_1RD0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6995_08 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RA_1LE0LB_1RF0LC_---0RC_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LA_1RE0RB_1LF0RC_---0LC_0LE1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_09 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RE---_0RF0RE_1LA0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LA_0RD1RC_1LE---_0LF0LE_1RA0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6995_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_0RD1RG_1RE0LF_0LF1RC_0LA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_0LD1LG_1LE0RF_0RF1LC_0RA1LF_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LC_1LD1RA_0RE0LF_1RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1RC_1RD1LA_0LE0RF_1LG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD1RF_1RE0LA_1LB1RD_1LF0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD1LF_1LE0RA_1RB1LD_1RF0LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_13 : ~halts (TM_from_str "1RB1LF_0LC1LB_---1LD_1RE0LA_1RF0RE_1RG1RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_---1RD_1LE0RA_1LF0LE_1LG1LD_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0LE_1LD1LA_0LG1RA_---0RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0RE_1RD1RA_0RG1LA_---0LC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_15 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LE1RD_0RC0RE_1LA0LB_1LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RE1LD_0LC0LE_1RA0RB_1RG0LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_16 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LF_1LE1LD_1RA0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RF_1RE1RD_1LA0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_17 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RC0LD_1LE0RF_1RF0LE_1LB0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LC0RD_1RE0LF_1LF0RE_1RB0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6995_18 : ~halts (TM_from_str "1RB1RA_0RC0LB_0RD0RA_0RE0RG_1LE1LF_0LA0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_0LD0LA_0LE0LG_1RE1RF_0RA0LE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_19 : ~halts (TM_from_str "1RB1RB_1LC0LG_---1RD_1LE1LD_0RF0LB_1RA0LG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_---1LD_1RE1RD_0LF0RB_1LA0RG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_20 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RB0LA_---0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LB0RA_---0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_21 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RG1LD_0RE0LB_1RA1RE_0LC1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LG1RD_0LE0RB_1LA1LE_0RC1LF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_22 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_---0RF_0RC0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_---0LF_0LC0RG_1LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_23 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_1RG0RE_---0RF_0RC0LD_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_1LG0LE_---0LF_0LC0RD_0RG0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6995_24 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RF_1RA1LE_0LF1RC_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LF_1LA1RE_0RF1LC_1RG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
