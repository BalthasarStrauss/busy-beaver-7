(* CTL7D_5576.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5576) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_00 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0RD_1RE1LD_---1RF_0RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0LD_1LE1RD_---1LF_0LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_01 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RD1LB_0RE---_1LA0RF_1RE0LF_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_0LD1RB_0LE---_1RA0LF_1LE0RF_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LC1LG_1LC1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RC1RG_1RC1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_03 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD1RE_1RE---_1LF0RE_1LG1LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD1LE_1LE---_1RF0LE_1RG1RD_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RC_0LE1LA_1RB0RB_0LG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LC_0RE1RA_1LB0LB_0RG1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_05 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_06 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RC_1RB0LE_1RF1LF_1LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RD0LC_1LB0RE_1LF1RF_1RC0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_07 : ~halts (TM_from_str "1RB0LB_1LC0RA_0RF0LD_1LE0LG_0RF1LB_1RF1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0LF0RD_1RE0RG_0LF1RB_1LF1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5576_08 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RD_0LF0LE_0RB0RC_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LD_0RF0RE_0LB0LC_1LA0RG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_09 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LG_0RB1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RG_0LB1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1RA0LG_0RB0LF_1LA---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RE_1LA0RG_0LB0RF_1RA---_0RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD0RB_1LE0LG_1LC1LF_0LF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1LD0LB_1RE0RG_1RC1RF_0RF1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RB_0LD1RA_1LF---_0LG0RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LB_0RD1LA_1RF---_0RG0LG_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_13 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1LG_1RC1RE_1RC1RF_1LB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA1RG_1LC1LE_1LC1LF_1RB0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_14 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RB_1RE1LG_1LA1RF_0RE---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1RD1LB_1LE1RG_1RA1LF_0LE---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5576_15 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RB_1LA0LF_1LA0RD_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1LB_1RA0RF_1RA0LD_1RG0RA_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_16 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0RB_1LE0LG_1LC1LF_0LF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD0LB_1RE0RG_1RC1RF_0RF1LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_17 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LC_0RE0RF_1RF0LA_1RE1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0RD1RC_0LE0LF_1LF0RA_1LE1LG_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5576_18 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1RG_0LB1RF_0RD0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE1LG_0RB1LF_0LD0LE_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_19 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RA1RF_0RE0LF_1RG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RE_1LA1LF_0LE0RF_1LG1RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_20 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD0LC_0RE1RA_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD0RC_0LE1LA_0RB1LF_0LG---_1RA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1LG_0RB---_0RF1RA_0RG1RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD1RG_0LB---_0LF1LA_0LG1LD_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_22 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LE_1LC1RD_1LF1LE_1LB---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RE_1RC1LD_1RF1RE_1RB---_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_23 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LF1LD_1LE1LG_0RA---_1RE0RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0RF1RD_1RE1RG_0LA---_1LE0LE_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5576_24 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_---1LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA0RF_---1RG_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
