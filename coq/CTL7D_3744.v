(* CTL7D_3744.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3744) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE0LG_---0LF_0LF1LC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA1RD_1LE0RG_---0RF_0RF1RC_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3744_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA1LD_0LE1LG_0LF0LA_1RC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA1RD_0RE1RG_0RF0RA_1LC---_1RC1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_02 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RF0LD_1RE0LG_0LB---_0RG0RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LF0RD_1LE0RG_0RB---_0LG0LA_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_03 : ~halts (TM_from_str "1RB0RC_1LC1LC_1LD1RA_0LE0LF_1RE1LC_0LG0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1RD1LA_0RE0RF_1LE1RC_0RG0RD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_04 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RF1LD_0LE1LG_1LB1LB_0LF0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LF1RD_0RE1RG_1RB1RB_0RF0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_05 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE1RB_1RA0LE_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE1LB_1LA0RE_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_06 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1LC0LE_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1RC0RE_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_07 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_1RE1LG_---0LF_1RA1LC_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_1LE1RG_---0RF_1LA1RC_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1RF_0RF0LE_1RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1LF_0LF0RE_1LA1LF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_09 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RD0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_10 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RC_1LG1LE_1RA1LF_0LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1RD1LC_1RG1RE_1LA1RF_0RE0RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3744_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1LG_1RE1LE_1LF0RA_0LB0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_0LD1RG_1LE1RE_1RF0LA_0RB0RF_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_12 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LF_0RE0LB_1RF1RG_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD0RF_0LE0RB_1LF1LG_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_13 : ~halts (TM_from_str "1RB0RC_1RC0RE_1RD1RG_1LB0LF_---1LF_0LD0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1LD1LG_1RB0RF_---1RF_0RD0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_14 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0RE_0RB0LC_1LF0LG_1LD0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD0LE_0LB0RC_1RF0RG_1RD0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_15 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD1LA_1RE---_1LF1RG_1LG0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD1RA_1LE---_1RF1LG_1RG0RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_16 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0LA_0RB1LE_1LD1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0RA_0LB1RE_1RD1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_17 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LA1LB_1RE1RG_---1RF_1RA1LB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LD_1RA1RB_1LE1LG_---1LF_1LA1RB_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_18 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LD1LC_0LE0LC_1LA0RG_0RA---_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1RD1RC_0RE0RC_1RA0LG_0LA---_1LG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_19 : ~halts (TM_from_str "1RB0RD_0LC1LB_1LD1LC_1RA1RE_1RF0LE_1RD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RB_1RD1RC_1LA1LE_1LF0RE_1LD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_20 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RE1LD_1LA0RG_1RF0LD_---1RC_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RB_1LE1RD_1RA0LG_1LF0RD_---1LC_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_21 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_22 : ~halts (TM_from_str "1RB0RD_0LC1RD_0LD1LC_1RE0LF_1RA---_1RE0LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_0RD1RC_1LE0RF_1LA---_1LE0RG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_23 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0RA_0LE1RG_1LF0LE_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD0LA_0RE1LG_1RF0RE_0LG0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3744_24 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LA1RC_1RA0LE_1LD0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1RA1LC_1LA0RE_1RD0RF_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
