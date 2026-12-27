(* CTL7D_2626.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2626) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD0LB_1RE---_1LF0RA_0LB0LE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LD0RB_1LE---_1RF0LA_0RB0RE_1LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_01 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LF0RD_0RE---_1LB0LE_0LG0LB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RF0LD_0LE---_1RB0RE_0RG0RB_0LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_02 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RE0LD_1LB1LC_0RD0RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LE0RD_1RB1RC_0LD0LF_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_03 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RC0RD_1LA1LD_1LF0RA_---0LB_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LC0LD_1RA1RD_1RF0LA_---0RB_0LE0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE1LD_0RA0LF_1RC0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE1RD_0LA0RF_1LC0RE_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_05 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_06 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD0LC_1RD1LE_1LC1RF_---0RA_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_0RD0RC_1LD1RE_1RC1LF_---0LA_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_07 : ~halts (TM_from_str "1RB1RG_1LB0RC_1LF1LD_1RE1LC_1RG0LD_1LE1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0LC_1RF1RD_1LE1RC_1LG0RD_1RE1LE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_08 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RD1LB_0RE0LD_1RF0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1LD1RB_0LE0RD_1LF0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RC1LD_0LE0LC_1RF1RB_0RA1RF_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LC1RD_0RE0RC_1LF1LB_0LA1LF_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_10 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD0LC_1RE0RA_0RG1RF_1RD---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD0RC_1LE0LA_0LG1LF_1LD---_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_1LE0RC_0LB1LD_1LG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_1RE0LC_0RB1RD_1RG---_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_0LC1RB_1RF0RG_---1RB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_0RC1LB_1LF0LG_---1LB_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_0RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_0RE1RD_1LF1RF_1RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD0RB_0LE1LD_1RF1LF_1LC0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF1RD_0RF0LB_1LB0RC_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RF1LD_0LF0RB_1RB0LC_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0LE1LD_1RA0RG_1RC0LE_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0RE1RD_1LA0LG_1LC0RE_1LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE1LA_0RC1RF_1LD0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LA0RD_0RE1RA_0LC1LF_1RD0LC_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_18 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD0LB_0RD1RE_0RF1RA_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD0RB_0LD1LE_0LF1LA_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RD0RE_1RA0RF_---1LE_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LD0LE_1LA0LF_---1RE_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_20 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RD1RC_0LE1LB_---1RF_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LD1LC_0RE1RB_---1LF_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_21 : ~halts (TM_from_str "1RB1RG_1LC1RC_---0LD_1LE0RE_1RF1LG_0RA1RF_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_---0RD_1RE0LE_1LF1RG_0LA1LF_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_22 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD0LC_0LE0RB_1LF1RA_1RF0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RD0RC_0RE0LB_1RF1LA_1LF0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2626_23 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LG1LA_0RG0LE_0LG0RF_0RE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RG1RA_0LG0RE_0RG0LF_0LE---_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2626_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA1LD_1RE0LC_0LC0LE_0LA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LA1RD_1LE0RC_0RC0RE_0RA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
