(* CTL7D_4034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4034_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0RE_1RF0LA_1RB0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LG_1RA0LE_1LF0RA_1LB0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1LA0RE_0RF0LA_0LD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RD_1RA0LE_0LF0RA_0RD1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_02 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RF_1LB0RE_1RC0LA_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LF_1RB0LE_1LC0RA_0LG0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_1RA0LA_0RD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_1LA0RA_0LD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_06 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_1RE0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_1LE0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RG_1LE0RA_1LF0LD_1RC1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD0LG_1RE0LA_1RF0RD_1LC1RE_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_08 : ~halts (TM_from_str "1RB0LF_0LC---_0RE1LD_1LC0LG_1LA1RE_1RD1RC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0LE1RD_1RC0RG_1RA1LE_1LD1LC_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LA_1RE---_0LA0RA_0RB0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RF1RA_1LE---_0RA0LA_0LB0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_11 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RE1RD_0RC---_1LA0RF_1RG0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RA_1LE1LD_0LC---_1RA0LF_1LG0RA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_12 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RE1LD_1LC0LA_0RA1RE_0LG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0LE1RD_1RC0RA_0LA1LE_0RG1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_13 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RE1LD_1LE0LE_0RA1RG_1RC---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_0LE1RD_1RE0RE_0LA1LG_1LC---_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_14 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LD1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0RD1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LE_0RA0LB_1LG1RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_---0RD_1RA1RE_0LA0RB_1RG1LG_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_16 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RB1RD_0RE---_1LA0LG_1RC0LA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1LB1LD_0LE---_1RA0RG_1LC0RA_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_17 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1RF_1LB0RE_1LD0LE_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1LF_1RB0LE_1RD0RE_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_18 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1LE1RG_1LA1RE_0LC1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1RE1LG_1RA1LE_0RC1RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_19 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RG_0LD0LE_1RF0LA_1RB---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LG_0RD0RE_1LF0RA_1LB---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_20 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LB0RD_1RE1LD_1LA1LG_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RB0LD_1LE1RD_1RA1RG_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_21 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RC_1LB0RF_1LC1LA_0LG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LC_1RB0LF_1RC1RA_0RG0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_22 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_1LE0RF_1LG1RA_0LA1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_1RE0LF_1RG1LA_0RA1RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_23 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_1LE1LD_1LG1RA_0LA1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_1RE1RD_1RG1LA_0RA1RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4034_24 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1LG1LF_1RE1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1RG1RF_1LE1RC_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
