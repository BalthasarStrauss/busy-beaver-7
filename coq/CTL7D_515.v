(* CTL7D_515.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 515) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_515_00 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RB_0LE0LD_---1LF_1RA0LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LB_0RE0RD_---1RF_1LA0RG_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_515_01 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RB_1LE0LD_---0RF_1RA0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LB_1RE0RD_---0LF_1LA0RG_1RF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_02 : ~halts (TM_from_str "1RB0RA_0RC1RF_1RD0RE_0LD0LE_1LF0LG_0LA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1LD0LE_0RD0RE_1RF0RG_0RA0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LA_1LE---_0LF0LE_1RF1LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RA_1RE---_0RF0RE_1LF1RC_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_04 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1LE_0LE1RE_1LF1LG_1RD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1RE_0RE1LE_1RF1RG_1LD1LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_05 : ~halts (TM_from_str "1RB0RA_1LB0LC_1RA1LD_1LD1LE_0LF---_0RC1RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1LA1RD_1RD1RE_0RF---_0LC1LG_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_06 : ~halts (TM_from_str "1RB0RA_1LB0RC_1RF1LD_0LE---_1LF0LC_0LG0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_1LF1RD_0RE---_1RF0RC_0RG0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_07 : ~halts (TM_from_str "1RB0RA_1LC---_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC---_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_08 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LD0LB_0RE0LF_1RF0RE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0RD0RB_0LE0RF_1LF0LE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_09 : ~halts (TM_from_str "1RB0RA_1LC0LB_1LD1LA_1RE0LC_0RF0RD_1RG---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1RD1RA_1LE0RC_0LF0LD_1LG---_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_10 : ~halts (TM_from_str "1RB0RA_1LC0LB_1LE0LD_1LB---_1RF0LC_1RG0RE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1RE0RD_1RB---_1LF0RC_1LG0LE_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_11 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RD1LC_---1RE_0RC0RF_1RA0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LD1RC_---1LE_0LC0LF_1LA0LG_1RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_12 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LC0RB_1RE1RF_1LG1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_0RE1RD_0RC0LB_1LE1LF_1RG1LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RD0LC_1LB0RE_0LA0RF_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1LD0RC_1RB0LE_0RA0LF_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1RA1RE_0LB0RF_1RG0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA1LE_0RB0LF_1LG0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_15 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LE0LD_1LC0LC_1RE0RF_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0RE0RD_1RC0RC_1LE0LF_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_16 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1LB1LG_1LE1RF_0RC1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1RB1RG_1RE1LF_0LC1RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_17 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LC0LF_1RA0RC_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LE0RD_1RC0RF_1LA0LC_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1RD1LC_1RA0LG_1LB0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1LD1RC_1LA0RG_1RB0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LE0LD_1RD1LC_1RA1LG_1LB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0RE0RD_1LD1RC_1LA1RG_1RB0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RA0LD_0RE1LE_0LB1RG_1LB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LA0RD_0LE1RE_0RB1LG_1RB1RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RD0RE_1RA0LE_1LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LD0LE_1LA0RE_1RG0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LF_0RA0RA_0LC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RF_0LA0LA_0RC1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_515_23 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LC0LC_1LF0RC_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RC0RC_1RF0LC_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_515_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_0RF1LD_0RF1RA_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_0LF1RD_0LF1LA_0RB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
