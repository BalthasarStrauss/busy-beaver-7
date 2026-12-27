(* CTL7D_3549.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3549) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3549_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LB_0LE0LG_1RF1RB_1LB1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RB_0RE0RG_1LF1LB_1RB1RB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_01 : ~halts (TM_from_str "1RB1LC_1LA1LC_1RD0LE_0RB0RC_0LA1LF_1LG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_1LD0RE_0LB0LC_0RA1RF_1RG1LD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3549_02 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LF_1RA1RE_0RG0RC_1RD0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD1RF_1LA1LE_0LG0LC_1LD0RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_1LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_1RB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3549_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RE1LC_1LF1RF_---0RG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LE1RC_1RF1LF_---0LG_0RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_---0LD_0LE1LF_1LF0RG_1RG1LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---0RD_0RE1RF_1RF0LG_1LG1RA_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RE0LD_0LC0LB_1RA1RG_0RA---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0LE0RD_0RC0RB_1LA1LG_0LA---_1LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_08 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RA_1RE0RC_0RF---_1LG1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LA_1LE0LC_0LF---_1RG1RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_09 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1RE_1LB0RA_1RF0LE_1RG0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1LE_1RB0LA_1LF0RE_1LG0LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_10 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RA_1LE0LC_0LF1LD_1RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LA_1RE0RC_0RF1RD_1LB0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_0RF0LC_1RF0RG_1RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_0LF0RC_1LF0LG_1LB---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_12 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0RD_1LE1RG_0LF0LE_1RF1LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RG0LD_1RE1LG_0RF0RE_1LF1RA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_13 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RG0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_14 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LC1LD_1LA0LA_0RG1LF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RC1RD_1RA0RA_0LG1RF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_15 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LD_1LA0LA_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RD_1RA0RA_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_16 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RG_1LE---_1RE0LF_1LA1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0LD0LG_1RE---_1LE0RF_1RA1RG_0RF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_17 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RE_0LE0LA_1RB1RF_1RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LE_0RE0RA_1LB1LF_1LG0RD_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3549_18 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RG_1RE0LA_---0RF_1LF1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RD1LG_1LE0RA_---0LF_1RF1LA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3549_19 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE---_1RC0RF_1RG1RA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE---_1LC0LF_1LG1LA_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_20 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RA0LB_1LA0LG_1LD1RF_0RE0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0LA0RB_1RA0RG_1RD1LF_0LE0LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_21 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_1RE1LA_0RG1LF_---0LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_1LE1RA_0LG1RF_---0RG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_22 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA0RA_0LB1LA_1LC0RF_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA0LA_0RB1RA_1RC0LF_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_0LD0RA_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_0RD0LA_1RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3549_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA1LD_0LC0LA_1RF1LE_---0RG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA1RD_0RC0RA_1LF1RE_---0LG_1LC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
