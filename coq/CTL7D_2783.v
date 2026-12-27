(* CTL7D_2783.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2783) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA0RB_0RF0LB_1RD1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD0RB_1RA0LB_0LF0RB_1LD1RA_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1RA_1LA0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1LA_1RA0RE_1LB0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_0LC1LA_0RC1RB_1RA---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LE0RD_0RC1RA_0LC1LB_1LA---_0RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_03 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_0RE---_0LC1RF_1LG1RF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_0LE---_0RC1LF_1RG1LF_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF1RD_0RB1RE_0RB1RC_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF1LD_0LB1LE_0LB1LC_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RB1LD_1LA0LE_1LF1RC_---1LD_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LB1RD_1RA0RE_1RF1LC_---1RD_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2783_06 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0LC_1LC0RF_0LA0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0RC_1RC0LF_0RA0LC_0RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_07 : ~halts (TM_from_str "1RB0LG_1RC0LB_0RD---_1RE1RA_1LF1RG_1LB1LF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_0LD---_1LE1LA_1RF1LG_1RB1RF_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LC1RD_0RE0LE_1LF0LA_1LD---_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RC1LD_0LE0RE_1RF0RA_1RD---_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0LF_0LD1RE_1RF---_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0RF_0RD1LE_1LF---_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RD_0RA1LE_1RF1LC_---1RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LD_0LA1RE_1LF1RC_---1LA_0RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2783_11 : ~halts (TM_from_str "1RB0LG_1RC1LG_0RD---_1RE1LA_1RF0RA_1LD0RE_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_0LD---_1LE1RA_1LF0LA_1RD0LE_1LC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LC---_1RA1LB_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RC---_1LA1RB_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LE1LD_1RC1LE_1RF0LF_1LG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0RE1RD_1LC1RE_1LF0RF_1RG1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LB0LE_1LB0RG_1RE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1LA1RD_0RB0RE_1RB0LG_1LE1RG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2783_15 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD0RA_0LE---_0LG1LF_1LD0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD0LA_0RE---_0RG1RF_1RD0RG_1LG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_16 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0LC0RA_1LF---_1RD0LF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1RE_0RC0LA_1RF---_1LD0RF_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_17 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD0LB_1RF1LE_---1LD_1RG0LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD0RB_1LF1RE_---1RD_1LG0RB_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_18 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD1LB_1RA0RB_1RA1LF_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD1RB_1LA0LB_1LA1RF_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_19 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1RA1LF_0LG0RC_0LB---_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1LA1RF_0RG0LC_0RB---_0LF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_20 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LF1LD_1LA---_0RA1LC_1RG0LC_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RF1RD_1RA---_0LA1RC_1LG0RC_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_21 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LE1LD_1LB---_1RF0LC_0RE0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0RE1RD_1RB---_1LF0RC_0LE0LG_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE1LE_0LF0LD_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0LE1RE_0RF0RD_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_23 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RB0LC_1RF---_1RA0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1LB0RC_1LF---_1LA0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2783_24 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
