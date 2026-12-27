(* CTL7D_4138.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG0LE_1LF1RE_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG0RE_1RF1LE_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF1RE_0RB1LB_---0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF1LE_0LB1RB_---0LG_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1LB_1RF1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1RB_1LF1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RF1RE_1LF1LB_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LF1LE_1RF1RB_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_04 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_1LE1LC_0RB1LB_0RG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_1RE1RC_0LB1RB_0LG1LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_05 : ~halts (TM_from_str "1RB1LC_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4138_06 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LE_0LA1RF_0RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RE_0RA1LF_0LG0RB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4138_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF0LD_1RA1LD_1LC0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF0RD_1LA1RD_1RC0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_08 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LA0LD_0RB1LA_0RF0RG_1RD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RA0RD_0LB1RA_0LF0LG_1LD0LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_09 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LA0LD_0RE1LA_0LC---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1RA0RD_0LE1RA_0RC---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1RD1RG_1RE0LD_0LF0LF_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1LD1LG_1LE0RD_0RF0RF_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LB1RD_1RE1LD_1LA0RD_1LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1RB1LD_1LE1RD_1RA0LD_1RD0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LC_1RE0LA_1RF---_1RG0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RC_1LE0RA_1LF---_1LG0RG_1RG0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_0RD0LD_1LA0LG_0RF0LC_1LF0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0LD0RD_1RA0RG_0LF0RC_1RF0RA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LF_1LE0RG_1RB1RA_0LA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0RF_1RE0LG_1LB1LA_0RA1RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_15 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD1LA_1RE1LC_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_0RD1RA_1LE1RC_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4138_16 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LD_1RA1RE_1RG0RF_0RC---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RD_1LA1LE_1LG0LF_0LC---_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4138_17 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1RB_1RE0RE_0RA0LF_1LG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1LB_1LE0LE_0LA0RF_1RG0RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_18 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0RF_0RE1LF_1LF1RC_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0LF_0LE1RF_1RF1LC_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_19 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0RE1RC_1RA0LE_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_0LE1LC_1LA0RE_1LG1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_20 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA0RA_1RB0LA_0RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA0LA_1LB0RA_0LG0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_21 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LA_0RE0RF_---0LF_1RA1LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RA_0LE0LF_---0RF_1LA1RD_1LD1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_22 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD0RF_0LE0LG_1RA0LC_1RC1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_1RD0LF_0RE0RG_1LA0RC_1LC1LE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_23 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD1LG_1LB0LE_1RC0RF_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_1LD1RG_1RB0RE_1LC0LF_1LC0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4138_24 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RE0LE_0LA1RF_0RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LE0RE_0RA1LF_0LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
