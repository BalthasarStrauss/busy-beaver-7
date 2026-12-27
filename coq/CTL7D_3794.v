(* CTL7D_3794.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3794) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3794_00 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1RD_0RB0LD_1LA0RC_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LE1LD_0LB0RD_1RA0LC_0RF1LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_01 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LA_1LE1RF_0LF0LE_0RA0LG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD0RA_1RE1LF_0RF0RE_0LA0RG_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_02 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_0LA1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_0RA1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3794_03 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1LF_1RA1RE_0RG0RC_0RA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1RF_1LA1LE_0LG0LC_0LA1LG_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_---1RE_1RF1RB_1LD0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_---1LE_1LF1LB_1RD0LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_05 : ~halts (TM_from_str "1RB1LC_1LA0LG_0LD1RF_1LE---_0RC0LF_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_0RD1LF_1RE---_0LC0RF_0LB0LF_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0RE_0RE0RG_1LF0LF_1LA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0LE_0LE0LG_1RF0RF_1RA---_1RE1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LE_0LE0LG_0RF0LE_1RB0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RE_0RE0RG_0LF0RE_1LB0RB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LC0LA_1RC0RF_0RG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RC0RA_1LC0LF_0LG1RD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RE1RB_1LC1RF_1RG1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LE1LB_1RC1LF_1LG1RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LF1RB_1LC1RF_1RG1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RF1LB_1RC1LF_1LG1RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LG_0LE0LD_1LB---_1LG1RF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RG_0RE0RD_1RB---_1RG1LF_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3794_12 : ~halts (TM_from_str "1RB1LC_1LA1LA_1RD1LF_1RA1RE_1RG0RC_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_1LD1RF_1LA1LE_1LG0LC_0LA0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD0RG_0RE0LD_1LB0RF_---1RC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_1LD0LG_0LE0RD_1RB0LF_---1LC_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LF_0RE0LG_1RF0RC_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RF_0LE0RG_1LF0LC_1LA1RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_0RF0RE_0RG1LA_1LB0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_0LF0LE_0LG1RA_1RB0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LA_0RF1RE_0RA1RF_1RB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RA_0LF1LE_0LA1LF_1LB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_17 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1LB0LF_0RD0RB_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1RB0RF_0LD0LB_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_18 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0LA_1LE1LC_0RF1RB_---0LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD0RA_1RE1RC_0LF1LB_---0RB_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_19 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LE_1RA0RA_1LF0LA_0RG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RE_1LA0LA_1RF0RA_0LG---_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_20 : ~halts (TM_from_str "1RB1LC_1LC---_1LD0RC_0LE0LC_1LF1LB_1RG0RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1RD0LC_0RE0RC_1RF1RB_1LG0LD_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_21 : ~halts (TM_from_str "1RB1LC_1LC0LD_0LE1LA_---0LE_1RF0LF_0RG1LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RD_0RE1RA_---0RE_1LF0RF_0LG1RD_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RF0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LF0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3794_24 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LB_1LA0LG_1RF0LB_0RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0RB_1RA0RG_1LF0RB_0LB0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
