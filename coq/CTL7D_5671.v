(* CTL7D_5671.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5671) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RB_1RB0RA_0LE1RD_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LB_1LB0LA_0RE1LD_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5671_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_0LG0LA_1LF0LD_1LB0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_0RG0RA_1RF0RD_1RB0LB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RG_---0LA_1LF0LD_1LB0RB_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LG_---0RA_1RF0RD_1RB0LB_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_03 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RB_0LA0RB_---1LF_1LA0LF_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD1LB_0RA0LB_---1RF_1RA0RF_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RA_0LA0RC_---0LF_1LG1LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD1LA_0RA0LC_---0RF_1RG1RF_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_---0LA_1LF0LG_0LA0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_---0RA_1RF0RG_0RA0LB_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_06 : ~halts (TM_from_str "1RB1LF_0LC0RA_1LE0RD_1RC1RF_0RB0LB_0LA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LA_1RE0LD_1LC1LF_0LB0RB_0RA1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_07 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1RD_1LC0RD_1LB1RA_---0LA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1LD_1RC0LD_1RB1LA_---0RA_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_08 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RD_1LE1RD_1LB1LF_1RD1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LD_1RE1LD_1RB1RF_1LD1RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RC_1LE1LC_1LG0LA_1RG0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LC_1RE1RC_1RG0RA_1LG0RE_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_10 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_1LB1RC_1RC0LG_0LE0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LE_1RB1LC_1LC0RG_0RE0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD0RB_1LD1LA_1LE1RC_---1LG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD0LB_1RD1RA_1RE1LC_---1RG_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_12 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0LE_0RE1RD_1LC0RD_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0RE_0LE1LD_1RC0LD_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_13 : ~halts (TM_from_str "1RB1LF_1LB1RC_0LE0RD_0RB0LE_1LA1RA_0LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0RE0LD_0LB0RE_1RA1LA_0RG0RC_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5671_14 : ~halts (TM_from_str "1RB1LF_1LC---_0LE0LD_0RB0LC_0RF0RB_0RG1RF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0RE0RD_0LB0RC_0LF0LB_0LG1LF_0RA1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_15 : ~halts (TM_from_str "1RB1LF_1LC---_0RG1LD_0RE1LG_0RF1RE_1LB0LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LG1RD_0LE1RG_0LF1LE_1RB0RD_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_16 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RE0RD_1LC0RB_1LB1RC_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LE0LD_1RC0LB_1RB1LC_1RG0RB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_17 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RG0LD_1LE---_0RA1LG_1RG0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0LG0RD_1RE---_0LA1RG_1LG0LE_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_18 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LC1RD_0RB1RE_0RD1LG_0RE0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RC1LD_0LB1LE_0LD1RG_0LE0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0RE_1LE0RB_0LA0LG_0LB1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0LE_1RE0LB_0RA0RG_0RB1RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_21 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RF1RD_1LE1RD_---1LB_0RC0RF_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1LF1LD_1RE1LD_---1RB_0LC0LF_1RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_22 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD---_0RE1RA_1RF1RE_1LF1LA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD---_0LE1LA_1LF1LE_1RF1RA_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_23 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0LA_1LE1LC_1LA1LF_1LD---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD0RA_1RE1RC_1RA1RF_1RD---_0LB0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5671_24 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_1LE1LA_0RF1LC_1LE1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_1RE1RA_0LF1RC_1RE1LB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
