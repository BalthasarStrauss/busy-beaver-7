(* CTL7D_1429.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1429) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_1LF---_0RA1RG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1RA1RD_0RE0RB_1RF---_0LA1LG_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1429_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1LD_1LC1LA_0RA0LG_---1RE_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1RE1RD_1RC1RA_0LA0RG_---1LE_1LE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1RD_1RC0RA_1LG1LF_0LB0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LF_1RE1LD_1LC0LA_1RG1RF_0RB0LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_03 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_0RB---_1LF1RE_0RB0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1RE0LD_0LB---_1RF1LE_0LB0RF_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1RD_1RC0RA_0LF1LE_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1RE1LD_1LC0LA_0RF1RE_0LD0RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1LD_1RE0LF_1LE0LA_0RD0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LA1RD_1LE0RF_1RE0RA_0LD0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1LD_1RE0LF_1LE0LA_0RD0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LA1RD_1LE0RF_1RE0RA_0LD0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1LD_1RE0LF_1LE0LA_0RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LA1RD_1LE0RF_1RE0RA_0LG0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1429_08 : ~halts (TM_from_str "1RB1RC_0LC1LA_---1RD_1RE0RA_1LF0LD_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_---1LD_1LE0LA_1RF0RD_1RG0RG_1LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_09 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_10 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RD1LC_0RG1LE_---0LF_0RB0LD_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_1LD1RC_0LG1RE_---0RF_0LB0RD_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_11 : ~halts (TM_from_str "1RB1RC_0LC1LB_0LF1RD_1LE0RA_1RA0LD_0LG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_0RF1LD_1RE0LA_1LA0RD_0RG0LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_12 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1LF---_0RA1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1RF---_0LA1LF_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_13 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1LF---_0RA1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1RF---_0LA1LF_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_14 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1LF---_0RA1RF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1RF---_0LA1LF_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_15 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1RF---_0RA1LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1LF---_0LA1RG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_16 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1RF---_0RA1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1LF---_0LA1LF_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_17 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1RF---_0RA1RF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1LF---_0LA1LF_1LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_18 : ~halts (TM_from_str "1RB1RC_0LC1RA_1LE0RD_1RE---_1LF0LC_1RG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LA_1RE0LD_1LE---_1RF0RC_1LG0RE_0LB0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_19 : ~halts (TM_from_str "1RB1RC_0LC1RC_1RE0LD_0LE0LC_0RF0RG_1LB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LC_1LE0RD_0RE0RC_0LF0LG_1RB1LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_20 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_1RE0LC_1LD1RG_0RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LD_1LF0RD_1LE0RC_1RD1LG_0LA0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_21 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RA0LD_1RE1RG_1RF0RB_0RG0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1LA0RD_1LE1LG_1LF0LB_0LG0RF_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_22 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RB0LD_0LE1LE_1LC1LG_1RA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LF_1LB0RD_0RE1RE_1RC1RG_1LA0LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_23 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LB0RD_1LE1RA_1LF0LF_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1RB0LD_1RE1LA_1RF0RF_1LA0RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1429_24 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LE1RD_0RC1RA_1LF1LE_0RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_1RE1LD_0LC1LA_1RF1RE_0LD0RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
