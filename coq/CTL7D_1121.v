(* CTL7D_1121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC0LD_1LE---_1RF0LE_1LG0RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LC0RD_1RE---_1LF0RE_1RG0LA_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC1LD_0LE---_1LA0LB_1RG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LC1RD_0RE---_1RA0RB_1LG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD1RC_1LE0RE_0LA1LA_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LD1LC_1RE0LE_0RA1RA_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD1RC_1RE1RB_0LA1LA_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LD1LC_1LE1LB_0RA1RA_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RE0LD_1LE0LG_1RF0LE_1LC0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LE0RD_1RE0RG_1LF0RE_1RC0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RE0LD_1LE0LG_1RF0LE_1LC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LE0RD_1RE0RG_1LF0RE_1RC0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RE0LD_1LE1LG_1RF0LE_1LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LE0RD_1RE1RG_1LF0RE_1RC0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1121_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RE1LD_0RD0LB_1RA0LF_1RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LE1RD_0LD0RB_1LA0RF_1LG---_0LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1LE---_0LB0RA_0RE1RG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_1RE---_0RB0LA_0LE1LG_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LC_1RA0LD_1RD0RB_0LG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RC_1LA0RD_1LD0LB_0RG---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD1LB_1RA0LG_0RA0LE_1RD0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD1RB_1LA0RG_0LA0RE_1LD0LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE1LD_1RA1LC_0LD0LC_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE1RD_1LA1RC_0RD0RC_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0LB1LD_---1LA_0LA1RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0RD_0RB1RD_---1RA_0RA1LG_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0RB1LF_0LC1LE_0LG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0RD_0LB1RF_0RC1RE_0RG0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0RB1LF_0LC1LE_0LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0RD_0LB1RF_0RC1RE_0RG0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LB_---0RE_1RF1RD_1RA0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD1RB_---0LE_1LF1LD_1LA0RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_16 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_1RE0LA_0LC1LA_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD1RC_1LE0RA_0RC1RA_1LD1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_17 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RC0LD_1LE---_1RF0LE_0LB0RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LC0RD_1RE---_1LF0RE_0RB0LA_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_18 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE0LD_0RB0LF_0LF1RD_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LE0RD_0LB0RF_0RF1LD_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_19 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RF1LD_1RA0LG_---0LF_0RA0LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LF1RD_1LA0RG_---0RF_0LA0RD_1LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_20 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1LB_1LE0LE_1RF---_1LG0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1RB_1RE0RE_1LF---_1RG0LA_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_21 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1LC_1RA0LF_0LF0LE_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1RC_1LA0RF_0RF0RE_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_22 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LG0LD_1RE1LA_1RF1RC_---1RB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RG0RD_1LE1RA_1LF1LC_---1LB_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1121_23 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0LC_1LE0RA_---0RF_1RA0LB_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD0RC_1RE0LA_---0LF_1LA0RB_1LF0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1121_24 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RE1LD_0LB---_0LE1LF_1LG1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LE1RD_0RB---_0RE1RF_1RG1LG_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
