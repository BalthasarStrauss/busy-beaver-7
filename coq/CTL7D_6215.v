(* CTL7D_6215.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6215) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD1LC_0LE---_1LA0RG_1RE1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD1RC_0RE---_1RA0LG_1LE1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_01 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RC_0LE1LB_1LA0RC_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LC_0RE1RB_1RA0LC_0RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LC_1RF1LE_---0LF_1LG0RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1RC_1LF1RE_---0RF_1RG0LB_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_03 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE1LA_1LA1LF_1LG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE1RA_1RA1RF_1RG0RC_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE1LE_1RA0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE1RE_1LA0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_05 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD0RA_1LD0LA_1LE0LF_0LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD0LA_1RD0RA_1RE0RF_0RA0RG_0RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_06 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LF_1LE---_0LE0RA_1LF1LA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD1RF_1RE---_0RE0LA_1RF1RA_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_07 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LF_0RE1RA_1LF0RG_0LB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RF_0LE1LA_1RF0LG_0RB0LC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6215_08 : ~halts (TM_from_str "1RB0RC_1LA---_1RD1RC_1LE1LG_0RC0LF_0LG0LE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LD1LC_1RE1RG_0LC0RF_0RG0RE_1LB1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_09 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RD0RB_1RE0LE_1LE1LF_1RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_0LD0LB_1LE0RE_1RE1RF_1LD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_1RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_11 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RA0LD_1LE1LF_1RA1LB_0LB---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0LA0RD_1RE1RF_1LA1RB_0RB---_0LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RF1LB_0LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LF1RB_0RB1RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LE---_1RF0LB_1RG0RF_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RE---_1LF0RB_1LG0LF_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_14 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1LE_0LD1RA_1LF0RB_1LG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD1RE_0RD1LA_1RF0LB_1RG1RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_15 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LC_1RA1RD_0RF1RF_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RC_1LA1LD_0LF1LF_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1RF_1RA0LG_1RB0RA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---0RD_1RE1LF_1LA0RG_1LB0LA_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LC0LD_1LE0LC_1RA1RF_0RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RC0RD_1RE0RC_1LA1LF_0LA0LG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_18 : ~halts (TM_from_str "1RB0RF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RD1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LD1RG_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6215_19 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB1LA_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB1RA_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6215_20 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB1LD_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB1RD_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_21 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_22 : ~halts (TM_from_str "1RB0RG_0LC---_0RA0LD_1RE1RC_1RF0LF_1LF1LD_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0LA0RD_1LE1LC_1LF0RF_1RF1RD_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_23 : ~halts (TM_from_str "1RB0RG_0LC1RA_0LG1LD_0LE1LC_1RF0RA_1RE---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_0RG1RD_0RE1RC_1LF0LA_1LE---_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6215_24 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_1RE1LA_1LC0LA_0LG0LE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RF_1LE1RA_1RC0RA_0RG0RE_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
