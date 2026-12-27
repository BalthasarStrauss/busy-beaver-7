(* CTL7D_5783.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5783) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5783_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RA_0LA1LE_0LF1RB_0LD1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LA_0RA1RE_0RF1LB_0RD1RB_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD1RA_1LE1LD_0RF0LE_0LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD1LA_1RE1RD_0LF0RE_0RD0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_02 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD1LB_1LE1RF_0RE0LD_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD1RB_1RE1LF_0LE0RD_1LG---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_03 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RC_1LE1RF_0LE0RB_1RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD0LC_1RE1LF_0RE0LB_1LG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_04 : ~halts (TM_from_str "1RB1RA_0LB0RC_1LD0LE_1LE0LG_0RA1LF_0RD0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB0LC_1RD0RE_1RE0RG_0LA1RF_0LD0RC_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_05 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RC1LD_1RA1LE_1LF0LB_---0LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LC1RD_1LA1RE_1RF0RB_---0RG_0LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_06 : ~halts (TM_from_str "1RB1RA_0RC---_1LB0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RB0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_07 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_1LE0LD_0LG0LF_0RB0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_1RE0RD_0RG0RF_0LB0LG_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_08 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC0LD_1LE1LF_0RB1LD_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RC0RD_1RE1RF_0LB1RD_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5783_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA0LG_1RA0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA0RG_1LA0LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_10 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LG1LD_0RE0LB_1LA1RE_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RG1RD_0LE0RB_1RA1LE_0LA0RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5783_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LE_1LF1RG_0RB1LB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RE_1RF1LG_0LB1RB_0RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0RG1LE_1RA0LE_---0RD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0LG1RE_1LA0RE_---0LD_0LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD1LC_0RE1LE_1RF0LE_1LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD1RC_0LE1RE_1LF0RE_1RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_15 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0LF_1LE0RF_0LE1RA_0LG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_0LD0RF_1RE0LF_0RE1LA_0RG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_16 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_17 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD0LC_1LE0LF_0RA1LC_1LG0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LB_1RD0RC_1RE0RF_0LA1RC_1RG0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_18 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD1LG_0LE---_0RA0LF_1LB0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD1RG_0RE---_0LA0RF_1RB0RC_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_19 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1LD_0RE1RG_1LB1RF_1RD1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RD1RD_0LE1LG_1RB1LF_1LD1LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_20 : ~halts (TM_from_str "1RB1RC_0LC0RC_1LF1RD_1RE0LG_1RC1RA_---0LA_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1RF1LD_1LE0RG_1LC1LA_---0RA_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_21 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD1LD_1LE0RA_0LF1RA_1LC1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD1RD_1RE0LA_0RF1LA_1RC1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_22 : ~halts (TM_from_str "1RB1RC_0RC1LG_0RD1RF_1LD0LE_1LB---_1RC0RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_0LD1LF_1RD0RE_1RB---_1LC0LA_1RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_23 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LG_0LE0RD_1LF0LD_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RG_0RE0LD_1RF0RD_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5783_24 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RA1LD_1RG0LE_0RF0LG_1LB---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_0LA1RD_1LG0RE_0LF0RG_1RB---_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
