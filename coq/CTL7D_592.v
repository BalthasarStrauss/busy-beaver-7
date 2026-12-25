(* CTL7D_592.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_00 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_1RF0RA_0LC---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_1LF0LA_0RC---_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_01 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_0RF1LA_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_0LF1RA_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_02 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_1RF1LA_0LC---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_1LF1RA_0RC---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_03 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE1LD_1LC0LG_---1RF_0RA1RE_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE1RD_1RC0RG_---1LF_0LA1LE_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_04 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE1LD_1LE1RF_0LF1LB_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE1RD_1RE1LF_0RF1RB_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_05 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE1RA_0LE1LG_1RF0LE_1LD---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE1LA_0RE1RG_1LF0RE_1RD---_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_592_06 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RF1LD_0RE0LG_---1LA_0RB1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LF1RD_0LE0RG_---1RA_0LB1LG_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_07 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LA0LD_0RE0LF_1RA0RG_0LC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RA0RD_0LE0RF_1LA0LG_0RC1RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_592_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LB_0RE1RF_1RA0LG_1LF0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RB_0LE1LF_1LA0RG_1RF0RE_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LB_1LA1LB_1RC0RF_---1RG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RB_1RA1RB_1LC0LF_---1LG_0RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LB_1RE0LG_1RC0RF_1LA0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RB_1LE0RG_1LC0LF_1RA0RB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_592_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1LD_1RB1LF_---1RA_1RE0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1RD_1LB1RF_---1LA_1LE0RG_0LC0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_592_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RG1LD_1RB1LF_---1RA_1RE0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0LG1RD_1LB1RF_---1LA_1LE0RG_0LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA1LD_0LC0LF_1LC0RG_0RB---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA1RD_0RC0RF_1RC0LG_0LB---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA1LD_0LC1LF_1LF0RG_1LA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA1RD_0RC1RF_1RF0LG_1RA---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_15 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RA0LC_1RF---_0RG0RC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LA0RC_1LF---_0LG0LC_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_16 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RA0LC_1RF---_1RG0RC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LA0RC_1LF---_1LG0LC_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_17 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RC0LC_1RF---_1RC0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LC0RC_1LF---_1LC0LG_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_18 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LD_1RG0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0RD_1LG0RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_19 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LD_1RG0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0RD_1LG0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_20 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0RG_0RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0LG_0LG1LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_21 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0RG_1RD0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0LG_1LD0RF_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_22 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_23 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_592_24 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1RG_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1LG_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
