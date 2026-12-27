(* CTL7D_3953.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3953) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3953_00 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LF0RD_1RE---_0RB1RG_1LE0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1RF0LD_1LE---_0LB1LG_1RE0RF_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_01 : ~halts (TM_from_str "1RB0RA_0RC1LC_1LD0RF_1LE---_1RA1RF_0LG1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RC_1RD0LF_1RE---_1LA1LF_0RG1RF_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RA1LD_0RE1LG_0LG0LF_0LE---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_0LA1RD_0LE1RG_0RG0RF_0RE---_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_03 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC1RE_0LF1LG_0LD0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC1LE_0RF1RG_0RD0RE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LE0LD_0LC0LG_1LF0RB_0RF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0RE0RD_0RC0RG_1RF0LB_0LF1LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE0LB_1LF---_1LA0LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RF0RD_1RE0RB_1RF---_1RA0RG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LF0RD_1RA1LE_0LC0LG_1LD0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RF0LD_1LA1RE_0RC0RG_1RD0RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_07 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LC_1RA0LE_1LC1LF_0LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RD0RC_1LA0RE_1RC1RF_0RG0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LG1LD_1LE0LC_0LF0RG_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RG1RD_1RE0RC_0RF0LG_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_10 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RB_1RE0RG_1LB0LF_1LC1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD0LB_1LE0LG_1RB0RF_1RC1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_11 : ~halts (TM_from_str "1RB0RB_0LC1LE_---1RD_1LA1RG_0LF1LE_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RE_---1LD_1RA1LG_0RF1RE_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_12 : ~halts (TM_from_str "1RB0RB_0LC1LG_0RF0RD_1LE1RA_1LF0LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RG_0LF0LD_1RE1LA_1RF0RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3953_13 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_1LE1RF_1LA0LE_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1LF_1RE1LF_1RA0RE_1LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_14 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0RD_0LE1LE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0LD_0RE1RE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_15 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD1RA_1LG1LE_1RB1LF_---0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LD1LA_1RG1RE_1LB1RF_---0RD_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_16 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA0LD_1RE0LE_0RB0LG_0LD1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA0RD_1LE0RE_0LB0RG_0RD1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_17 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_0LC0LG_1RA0RC_0LC---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LE0RD_0RC0RG_1LA0LC_0RC---_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_18 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LG0LD_0LE0LD_1RE1LF_---0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RG0RD_0RE0RD_1LE1RF_---0RA_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_19 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RC0LD_0LC0RE_1RF---_0RA0LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LC0RD_0RC0LE_1LF---_0LA0RB_0RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3953_20 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_1RF0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_21 : ~halts (TM_from_str "1RB0RB_1LC1LD_---1RB_1LA0LE_1RF0LF_0RG1LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_---1LB_1RA0RE_1LF0RF_0LG1RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_22 : ~halts (TM_from_str "1RB0RB_1LC1LG_1RD0RA_0RG1LE_---0LF_1RD0LD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_1LD0LA_0LG1RE_---0RF_1LD0RD_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3953_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LE_0RB0LG_0RB1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RE_0LB0RG_0LB1RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
