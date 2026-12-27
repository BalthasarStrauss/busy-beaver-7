(* CTL7D_2536.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2536) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RE0LD_1LB1LF_---0RF_1LD1RA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LE0RD_1RB1RF_---0LF_1RD1LA_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_1RB0LD_1RE---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_1LB0RD_1LE---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_---0LD_1RE0LE_0RF0LB_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_---0RD_1LE0RE_0LF0RB_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2536_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE1LD_1LC0LC_1RF0RG_1LA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE1RD_1RC0RC_1LF0LG_1RA1LA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_04 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RF_1LF1RE_0RA0LA_1RD0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LF_1RF1LE_0LA0RA_1LD0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_05 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD---_1LE0RA_1LF1LA_0LG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD---_1RE0LA_1RF1RA_0RG0RE_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2536_06 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1RE_1LE0RG_0LF---_1RA0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD1LE_1RE0LG_0RF---_1LA0RC_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD1LD_1RF1LE_---1LC_0LG1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_0RD1RD_1LF1RE_---1RC_0RG1RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LG_1RE1RG_0RF0LA_1LB---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD1RG_1LE1LG_0LF0RA_1RB---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1RA_1LF1LE_0RG0LD_1LB0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD1LA_1RF1RE_0LG0RD_1RB0LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_10 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0RA_0LE1LD_1LF0LF_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0LA_0RE1RD_1RF0RF_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_11 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RA1RD_1RE1LF_1LE1RD_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LA1LD_1LE1RF_1RE1LD_1RC0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2536_13 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RB_1LE0LC_1RA1RF_1RE0LD_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LB_1RE0RC_1LA1LF_1LE0RD_0LF0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_14 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_1LE1LA_1RF0LD_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD1LA_1RE1RA_1LF0RD_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_15 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1RB_0LE0LF_---1RC_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD1LB_0RE0RF_---1LC_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_16 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_0RE0LF_0LC1RC_1LD0LD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_0LE0RF_0RC1LC_1RD0RD_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_17 : ~halts (TM_from_str "1RB0RG_1LC---_1RD0LC_1LE0RA_1RD0LF_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD0RC_1RE0LA_1LD0RF_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_18 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RF1LD_0LE0RD_1LB1LC_1LE1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LF1RD_0RE0LD_1RB1RC_1RE1LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_19 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE0LD_0LC0LG_1RE0RF_1RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RE0RD_0RC0RG_1LE0LF_1LA---_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE---_0LC0LC_1RB1LB_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE---_0RC0RC_1LB1RB_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2536_22 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG0LE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RG0RE_1RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_23 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LF_0RC0RC_1RD0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF0RD_1LA0RF_0LC0LC_1LD0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2536_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF0LD_1RD1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF0RD_1LD1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
