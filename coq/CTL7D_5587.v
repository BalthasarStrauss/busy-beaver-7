(* CTL7D_5587.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5587) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_00 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RG0RD_0RC1RE_1LF0LA_---1RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LG0LD_0LC1LE_1RF0RA_---1LC_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_01 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LF0RB_1RE0LC_0RB0LF_0LA0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_1RF0LB_1LE0RC_0LB0RF_0RA0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RB0LC_1RA0RE_1LF1RE_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LB0RC_1LA0LE_1RF1LE_1LA0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_03 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RE0LD_1LA0LG_0LF1LG_---0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LE0RD_1RA0RG_0RF1RG_---0LA_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_1LB0LD_0RG0LF_0LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LA_1RB0RD_0LG0RF_0RD0RG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_05 : ~halts (TM_from_str "1RB1LG_1RC1RC_0LD---_1LF0RE_0RF1RE_1LD0LG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_0RD---_1RF0LE_0LF1LE_1RD0RG_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_06 : ~halts (TM_from_str "1RB1RA_0LC1LC_0RG1LD_0LE1LF_0LF---_1RG0LB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RC_0LG1RD_0RE1RF_0RF---_1LG0RB_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_07 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LC1RD_1LF1LE_1RG0LD_0RB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RC1LD_1RF1RE_1LG0RD_0LB1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_08 : ~halts (TM_from_str "1RB1RA_0RC1RA_0LD1RD_1LE---_0RB0LF_1LG0LE_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LA_0RD1LD_1RE---_0LB0RF_1RG0RE_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_09 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RE1LD_1LE0LC_1LF1LD_0LB0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1LE1RD_1RE0RC_1RF1RD_0RB0LA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_10 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LG0LD_1LE0LF_0RF1LD_---0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RG0RD_1RE0RF_0LF1RD_---0LB_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5587_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0RF_0LG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0LF_0RG0LA_0RF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5587_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_1RF0LF_0LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_1LF0RF_0RG0LA_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_13 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RF0RB_1LE0LF_0LB0LE_0RA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LF0LB_1RE0RF_0RB0RE_0LA1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_14 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_1LA1LC_1LG1RF_1RE0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LA1RD_1RA1RC_1RG1LF_1LE0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_15 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0LD0LE_0RE1LB_1RC0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0RD0RE_0LE1RB_1LC0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_16 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0RF_0RE1LD_0RC0LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0LF_0LE1RD_0LC0RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_17 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD0RG_1LE1RD_0RC1LF_1LB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_1RD0LG_1RE1LD_0LC1RF_1RB0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_18 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD0RB_1LB1RC_0LF---_1LF1LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1LD0LB_1RB1LC_0RF---_1RF1RG_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5587_19 : ~halts (TM_from_str "1RB1RC_1LA1RB_---0RD_1LD0LE_0RA0LF_1LG1LA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LB_---0LD_1RD0RE_0LA0RF_1RG1RA_1RE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5587_20 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF1RD_0LF1LE_1RC0LD_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF1LD_0RF1RE_1LC0RD_1LG0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_21 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_0LF0LD_1RA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_0RF0RD_1LA0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_22 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LF1RD_---1RE_1LF1LG_0LE1LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RF1LD_---1LE_1RF1RG_0RE1RG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_23 : ~halts (TM_from_str "1RB1RD_0LC1LF_1RD1LB_1RE0LG_1RA1RD_---1LC_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_1LD1RB_1LE0RG_1LA1LD_---1RC_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5587_24 : ~halts (TM_from_str "1RB1RD_0RC0RG_0RD0RB_1LE---_0RA1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_0LD0LB_1RE---_0LA1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
