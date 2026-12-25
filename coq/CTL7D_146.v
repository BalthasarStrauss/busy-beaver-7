(* CTL7D_146.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 146) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_146_00 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RA_1LE0RC_---0LF_0LA0LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LA_1RE0LC_---0RF_0RA0RD_1RC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_146_01 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RA_1LE0RC_---0LF_0LA0LD_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD1LA_1RE0LC_---0RF_0RA0RD_1RF1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_02 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RA_1LE1LE_0RE0LF_1LG---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LA_1RE1RE_0LE0RF_1RG---_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_03 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RG1LD_0LE0LD_0RA0LF_1LC---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_1LG1RD_0RE0RD_0LA0RF_1RC---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_04 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LD1RC_0RF0LE_1LB0LA_1RE1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1RD1LC_0LF0RE_1RB0RA_1LE1LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LG1LD_0RB---_1LF0RA_0RG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RG1RD_0LB---_1RF0LA_0LG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_06 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1LD_0RE0LA_1LA1RD_1LG0RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_---1RD_0LE0RA_1RA1LD_1RG0LE_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1LD_0RE0LA_1LA1RD_1LG0RE_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_---1RD_0LE0RA_1RA1LD_1RG0LE_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA0LD_1LE0LB_1LA1RA_---0RC_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0LA0RD_1RE0RB_1RA1LA_---0LC_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_09 : ~halts (TM_from_str "1RB1LG_0RC0LB_1RD1RF_1LE0RF_1RD1LE_0LA1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_1LD1LF_1RE0LF_1LD1RE_0RA1LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1RF_0LA1LE_1LD1LD_---1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1LF_0RA1RE_1RD1RD_---1LG_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA0RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LB1RC_0LE0RF_0RB1LD_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RB1LC_0RE0LF_0LB1RD_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LB1RC_0LE1RB_0RB1LF_0LE0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RB1LC_0RE1LB_0LB1RF_0RE0RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RD_1LB0RF_1RF---_0LA0LC_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LD_1RB0LF_1LF---_0RA0RC_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_15 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RD_1LB0RF_1RF---_0LA1LB_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LD_1RB0LF_1LF---_0RA1RB_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_16 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF0RF_0LA0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD0LA_1LE---_1RF0LF_0RA0RG_0RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_17 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF1RB_0LA0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD0LA_1LE---_1RF1LB_0RA0RG_0RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF1RD_0LA0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD0LA_1LE---_1RF1LD_0RA0RG_0RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_19 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1RE_0LE0LF_1LF0LE_1LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0LD1LE_0RE0RF_1RF0RE_1RA0RE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_20 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD1RA_0RE0LG_1RF---_1LA0LD_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD1LA_0LE0RG_1LF---_1RA0RD_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_21 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LE_1LC1RG_1RF0LC_1RA---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RE_1RC1LG_1LF0RC_1LA---_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_22 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_1LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_146_23 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_1LF1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_146_24 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LE_0RB0LF_1RC0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RE_0LB0RF_1LC0RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
