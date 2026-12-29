(* CTL7D_6302.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6302) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_1RF1LA_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_1LF1RA_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_01 : ~halts (TM_from_str "1RB0RB_0RC---_0RD1RE_0RE1LG_1LF0LA_0LF0RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_0LD1LE_0LE1RG_1RF0RA_0RF0LA_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_02 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0RF_1LE---_0LE1RA_0RB1LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_0LD0LF_1RE---_0RE1LA_0LB1RB_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_03 : ~halts (TM_from_str "1RB0RB_0RC1LE_0RD---_0RE0RB_0RF1LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_0LD---_0LE0LB_0LF1RA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_04 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LA0RG_1LE1RE_1RC0LF_1LE0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_1RA0LG_1RE1LE_1LC0RF_1RE0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_05 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_1LE0LD_1RE1LA_0LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_1RE0RD_1LE1RA_0RA1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6302_06 : ~halts (TM_from_str "1RB0RC_1RC1LA_1RD0RB_1RE---_1LF1RE_1LB0LG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1LD0LB_1LE---_1RF1LE_1RB0RG_1RG0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_07 : ~halts (TM_from_str "1RB0RC_1RC1RB_0RD0RC_0RE0LG_1LF---_0LF1LB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LB_0LD0LC_0LE0RG_1RF---_0RF1RB_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_08 : ~halts (TM_from_str "1RB0RD_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG1RD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG1LD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_09 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RG1LD_1LA0LG_1RF0RD_0LF1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_1LG1RD_1RA0RG_1LF0LD_0RF1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6302_10 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1RG_1LE0LG_0RB0LF_1LF1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD1LG_1RE0RG_0LB0RF_1RF1RA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_11 : ~halts (TM_from_str "1RB0RD_1RC1RA_1RD0LD_1LE0RC_---0LF_1LG1RC_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1LD0RD_1RE0LC_---0RF_1RG1LC_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA1LD_1LC0LD_1RF1RA_0LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA1RD_1RC0RD_1LF1LA_0RC1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_13 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LG_0LC0RA_0RF0RC_1RD0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RG_0RC0LA_0LF0LC_1LD0RB_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_14 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_0RG1RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_0LG1LB_0RA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_15 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0RA_1RE1LF_0LC---_1LG0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0LA_1LE1RF_0RC---_1RG0RE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_16 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG1LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG1RE_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_17 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LG1LD_0RD0LE_1LF---_1RA0LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RG1RD_0LD0RE_1RF---_1LA0RB_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_18 : ~halts (TM_from_str "1RB0RF_0RC0RB_0RD1LF_1LE---_0LE1RA_1LG0RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_0LD1RF_1RE---_0RE1LA_1RG0LF_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_19 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD0LC_1LA1LG_1RF1RE_1LC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD0RC_1RA1RG_1LF1LE_1RC0LA_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB1LD_1LE0LA_1LC0LB_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB1RD_1RE0RA_1RC0RB_1LG0RD_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LB_0LF1LE_1LA---_1LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LD0RB_0RF1RE_1RA---_1RG0LA_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_22 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LC0RD_---1LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RC0LD_---1RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_23 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LC0RD_0RG1LE_0LE1RA_0RB0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RC0LD_0LG1RE_0RE1LA_0LB0LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6302_24 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
