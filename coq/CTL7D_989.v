(* CTL7D_989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_00 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD1RB_1LE0LD_0RB1LE_1RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD1LB_1RE0RD_0LB1RE_1LE1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_01 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RB_1LE1LD_---1LA_0RA1LG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LB_1RE1RD_---1RA_0LA1RG_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_02 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RB_1LE1RF_---1LA_0RA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LB_1RE1LF_---1RA_0LA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RE_1LA1RD_0RG1LF_0LB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD1LE_1RA1LD_0LG1RF_0RB0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_04 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RE_1LB1LA_0LA0RF_1RC0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD1LE_1RB1RA_0RA0LF_1LC0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_05 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RE_1LB1LA_0LE0RF_1RC0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD1LE_1RB1RA_0RE0LF_1LC0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_06 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RA_1LA0LE_0LF0LD_1RF1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LA_1RA0RE_0RF0RD_1LF1LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_989_07 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RB_1RE0RA_0RF0RA_1LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LB_1LE0LA_0LF0LA_1RG---_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_989_08 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RB_1RE0RA_0RF1LD_1LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LB_1LE0LA_0LF1RD_1RG---_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_09 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RF_1RE1LD_0LA1LG_1RA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LF_1LE1RD_0RA1RG_1LA1RE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_10 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0RF_1LE1RA_1LA1RG_---0LD_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0LD0LF_1RE1LA_1RA1LG_---0RD_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_11 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RD_0RE0LA_1LF1RB_0LF0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LD_0LE0RA_1RF1LB_0RF0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_12 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD0RE_1RE0RF_1LC1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD0LE_1LE0LF_1RC1RF_1RA0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_13 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RB_1LE1LG_0LF0LE_1RF0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LB_1RE1RG_0RF0RE_1LF0LB_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_14 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RF_0LE0RG_0LE1LA_1LD0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LF_0RE0LG_0RE1RA_1RD0LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_15 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RF_0LE1RG_0LE1LA_1LD0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LF_0RE1LG_0RE1RA_1RD0LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_16 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RF_0LE1RG_0LE1LA_1LD0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LF_0RE1LG_0RE1RA_1RD0LF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_17 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_0RA0LC_1RF0LF_0RG---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0RE_0LA0RC_1LF0RF_0LG---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_989_18 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD1LD_1LD0RE_1LG0LF_0LE---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0LD1RD_1RD0LE_1RG0RF_0RE---_1RA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_989_19 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RA_1LE0LD_0RF0LB_---1RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LA_1RE0RD_0LF0RB_---1LG_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_989_20 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RA_1LE0LD_0RF1LB_---1RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LA_1RE0RD_0LF1RB_---1LG_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_21 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RE_1LE0LD_0LF0LC_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_1RD0LE_1RE0RD_0RF0RC_0LA1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_22 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LB---_1LE0RG_1LF0LF_1LA0LE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RB---_1RE0LG_1RF0RF_1RA0RE_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_23 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD0LG_1RE1LA_0RA1RF_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RD0RG_1LE1RA_0LA1LF_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_989_24 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD1RG_1RA0LE_0RA1LF_1LE0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RD1LG_1LA0RE_0LA1RF_1RE0RB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
