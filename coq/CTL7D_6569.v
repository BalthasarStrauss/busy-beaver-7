(* CTL7D_6569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_00 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LA_1LE0RB_0RB0LF_0LG1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD0RA_1RE0LB_0LB0RF_0RG1RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_1LE1RE_1LB1RF_1RA0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_1RE1LE_1RB1LF_1LA0RG_0LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LG_1LE1RB_1RF1LD_1RA1RF_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RG_1RE1LB_1LF1RD_1LA1LF_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE0LD_0RF0LD_1LC1RA_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE0RD_0LF0RD_1RC1LA_0RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RC_1RE0RA_1LF0LF_1RD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LC_1LE0LA_1RF0RF_1LD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6569_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_0LE0RA_1RF1LE_1RB1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA0RD_0RE0LA_1LF1RE_1LB1LG_1LF0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_06 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LG_1RE1LE_0RG0LF_1LB1RD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RG_1LE1RE_0LG0RF_1RB1LD_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_07 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1LE1RE_0LF0RD_0RG0LE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1RE1LE_0RF0LD_0LG0RE_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_08 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1LE1RE_0LF0RD_1RB0LE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1RE1LE_0RF0LD_1LB0RE_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_09 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RA_1LE1RE_0LF0RG_1RD0LE_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LA_1RE1LE_0RF0LG_1LD0RE_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_10 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_---0RC_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_---0LC_1RG0LA_1RB0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_11 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0LD1LE_1LB0LE_1LD0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0RD1RE_1RB0RE_1RD0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_12 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1LB1LE_1LB0LD_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1RB1RE_1RB0RD_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_13 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RD1RC_1LE0RF_0LF0RF_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LD1LC_1RE0LF_0RF0LF_0LA1RG_0RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6569_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LC0LD_0LE1RC_0RF1RA_1RA---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RC0RD_0RE1LC_0LF1LA_1LA---_1LE1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6569_15 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_0RA0RG_0RF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RC_0LA0LG_0LF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6569_16 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_17 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE1RA_1RF---_1RG0RA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE1LA_1LF---_1LG0LA_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_18 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RE1LD_1RB1LG_0RF1RA_1RD---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LE1RD_1LB1RG_0LF1LA_1LD---_0RD1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LD0LD_0RF1RE_1RC0RD_1LG1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RD0RD_0LF1LE_1LC0LD_1RG1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_20 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_0RE1RA_1LG0RF_1RA1RE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD1RC_0LE1LA_1RG0LF_1LA1LE_0LF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG0LD_1LA0LD_0LF---_1LC0RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LG0RD_1RA0RD_0RF---_1RC0LG_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1RE1LC_0RA1LA_---1RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1LE1RC_0LA1RA_---1LG_1RA0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6569_24 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RE_0LE0RE_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LE_0RE0LE_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
