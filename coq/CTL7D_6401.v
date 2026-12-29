(* CTL7D_6401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6401_00 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LD_1LA1LC_1LG1RF_---0RE_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RD_1RA1RC_1RG1LF_---0LE_1RG1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RD1LE_0RF0LC_1LB1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LD1RE_0LF0RC_1RB1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_02 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF0LA_0LG1LE_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF0RA_0RG1RE_1LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_03 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_0RD0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_0LD0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_04 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD0RA_1LB1LF_0RD1LD_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1LD0LA_1RB1RF_0LD1RD_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_05 : ~halts (TM_from_str "1RB1RB_0LC0LE_1LE0RD_1RC1LG_1LD0LF_1LB---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0RE_1RE0LD_1LC1RG_1RD0RF_1RB---_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LG1LD_0LE0LC_1RE1LF_1RA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RG1RD_0RE0RC_1LE1RF_1LA1LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_07 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0LD_1LE---_1LE0LF_0LF1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0RD_1RE---_1RE0RF_0RF1LA_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_08 : ~halts (TM_from_str "1RB1RC_0RC0LF_0RD0LE_1LE1RD_0LA1LB_1LG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_0LD0RE_1RE1LD_0RA1RB_1RG1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6401_09 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0RB_0LE1LC_1LA1RF_1LG---_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1RD0LB_0RE1RC_1RA1LF_1RG---_0RD1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_10 : ~halts (TM_from_str "1RB1RC_1LA---_0RD0RC_1RE1RF_0RF1RA_1LF0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0LD0LC_1LE1LF_0LF1LA_1RF0RG_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_11 : ~halts (TM_from_str "1RB1RC_1LA0LB_1LB0RD_1RE0RG_1RF1LC_1LD---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_1RB0LD_1LE0LG_1LF1RC_1RD---_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_12 : ~halts (TM_from_str "1RB1RD_0RC1RA_0LD1RF_1LE---_0LF0LE_0RG0RA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0RD1LF_1RE---_0RF0RE_0LG0LA_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_13 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LC1RD_0RG0RE_---0RF_0RD0LC_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RC1LD_0LG0LE_---0LF_0LD0RC_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_14 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0RD_1LF1RD_0RG0RF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0LD_1RF1LD_0LG0LF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_15 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_---1RE_1RG1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_---1LE_1LG1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_16 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LC1RE_1RG1LF_0RB0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RC1LE_1LG1RF_0LB0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_17 : ~halts (TM_from_str "1RB1RE_1LC0LE_0LB1RD_1LB0RD_0LF0RG_1RF1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0RB1LD_1RB0LD_0RF0LG_1LF1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RG0LD_0LE0LC_1RF1LD_1RB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LG0RD_0RE0RC_1LF1RD_1LB1LC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LB0LD_1LE---_0RA1LB_0RA1RB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RB0RD_1RE---_0LA1RB_0LA1LB_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LD_0RE0LC_1LA0RF_1RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RD_0LE0RC_1RA0LF_1LG---_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_21 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD1LG_1LE1RE_1RA0LF_0LF0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1LD1RG_1RE1LE_1LA0RF_0RF0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_22 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1LD_0LC1LB_1LD0RF_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1RD_0RC1RB_1RD0LF_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_23 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD1RB_1LG0LE_0RG1LF_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD1LB_1RG0RE_0LG1RF_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6401_24 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD1RD_1LC0RE_1LF1RF_1LA---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_0RD1LD_1RC0LE_1RF1LF_1RA---_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
