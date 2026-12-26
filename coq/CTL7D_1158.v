(* CTL7D_1158.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1158) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LA0LD_1RE0LE_0RB0LF_1LG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RA0RD_1LE0RE_0LB0RF_1RG1LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LD_1RF1LA_1LF0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RD_1LF1RA_1RF0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RD1LA_1LE1RD_0LA1LF_---1LG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LD1RA_1RE1LD_0RA1RF_---1RG_0RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RG1LD_1RE0LD_1RA1RC_0LF0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LG1RD_1LE0RD_1LA1LC_0RF0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_04 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RA0RE_1RF0LB_0LG1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA0RB_1LA0LE_1LF0RB_0RG1RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LF0RD_1RG1RE_0RB0LE_1LE1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RF0LD_1LG1LE_0LB0RE_1RE1RF_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RG1LD_0RE0RC_1LA0LF_1LE0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LG1RD_0LE0LC_1RA0RF_1RE0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_07 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA1LC_0RF0LE_0LF---_0LC0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA1RC_0LF0RE_0RF---_0RC0LG_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LB_1RE1LF_1LF1RA_0LG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RB_1LE1RF_1RF1LA_0RG1RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_09 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD1RA_0LD0LE_1LF1LE_1LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD1LA_0RD0RE_1RF1RE_1RA1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_10 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RF1RD_0RE0LD_1LB0RG_0RA0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1LF1LD_0LE0RD_1RB0LG_0LA0LB_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF1RG_0RB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF1LG_0LB1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_12 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1LB1LD_1RF0RA_0RC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1RB1RD_1LF0LA_0LC1LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RE_1LB1LD_0RG1RF_1RA1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LE_1RB1RD_0LG1LF_1LA1RA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_14 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_15 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA1LG_1LC1RE_0RF0LC_1LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA1RG_1RC1LE_0LF0RC_1RG0LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_16 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1RG_0RF0LE_1LE0LC_0RE0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1LG_0LF0RE_1RE0RC_0LE0LA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_17 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1RA0LE_1LD0LD_1RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1LA0RE_1RD0RD_1LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_18 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_1RA0LE_1LD0LD_1LC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_1LA0RE_1RD0RD_1RC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_19 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD1RA_1LE1RA_0LF0LA_1LB0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD1LA_1RE1LA_0RF0RA_1RB0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_20 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RC_1RG0LE_1LF1LE_0LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LC_1LG0RE_1RF1RE_0RD0RF_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD---_1RA0LE_1LD0RF_1LC0LC_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD---_1LA0RE_1RD0LF_1RC0RC_0LE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1158_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD---_1LE1RA_1RD1LF_1RA1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD---_1RE1LA_1LD1RF_1LA1RG_1RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_23 : ~halts (TM_from_str "1RB0RE_0LC0LE_---1LD_0LE0RE_1RF0LF_1RG1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_---1RD_0RE0LE_1LF0RF_1LG1RB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1158_24 : ~halts (TM_from_str "1RB0RE_0LC0RB_1RF1LD_1LE0LC_1RA0LD_1RF1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LB_1LF1RD_1RE0RC_1LA0RD_1LF1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
