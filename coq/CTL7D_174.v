(* CTL7D_174.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 174) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_0LE0RD_1LE---_0LF0LG_1LA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_0RE0LD_1RE---_0RF0RG_1RA0RD_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_01 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RD0RB_1LE---_0LF0LG_1LA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_0LD0LB_1RE---_0RF0RG_1RA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RG0RD_1LE---_0LF0LG_1LA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_0LG0LD_1RE---_0RF0RG_1RA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_03 : ~halts (TM_from_str "1RB1RG_0LC0RC_---1RD_1RE0RA_0LF0RA_1LA1LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_---1LD_1LE0LA_0RF0LA_1RA1RF_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_04 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RA1LB_0RE0LF_1RC1LA_1LC1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LA1RB_0LE0RF_1LC1RA_1RC1LE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_---1LD_1LE0RA_0LF0RC_0RG0LD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_---1RD_1RE0LA_0RF0LC_0LG0RD_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE0LD_1LC1LB_1LA1RC_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LE0RD_1RC1RB_1RA1LC_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_0RB1LE_1LC0LD_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD1LC_0LB1RE_1RC0RD_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_0RB1LE_1LC0LD_1RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD1LC_0LB1RE_1RC0RD_1LA1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_09 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RF0RD_0LE0RA_1LB1LA_0RE---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1LF0LD_0RE0LA_1RB1RA_0LE---_1LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_10 : ~halts (TM_from_str "1RB1RG_0LC1LG_0RA1LD_1RC1RE_---0LF_1LC1LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0LA1RD_1LC1LE_---0RF_1RC1RF_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_11 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LA1LD_1LE0LF_0RF---_1LB0RF_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1RA1RD_1RE0RF_0LF---_1RB0LF_1RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_12 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LD_0LE1LB_1LF0RB_0RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0RD1RD_0RE1RB_1RF0LB_0LA1LF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_13 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RB_0LE0LD_1LF1LC_1RA---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0LB_0RE0RD_1RF1RC_1LA---_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_14 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_15 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD0LE_1RE0RF_1LC1LB_0LA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD0RE_1LE0LF_1RC1RB_0RA1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_16 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RC_0LE0LD_1RF0LC_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LC_0RE0RD_1LF0RC_0LA0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_17 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD0RA_0LE1LD_1LB1LF_0LD0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1LD0LA_0RE1RD_1RB1RF_0RD0RA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_18 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LB0LD_1LE1LC_0RF0LD_1RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_1RB0RD_1RE1RC_0LF0RD_1LA1LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_19 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RB_1LE0LC_0RA1LB_---0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LB_1RE0RC_0LA1RB_---0RC_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_20 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE1LA_0RB0LF_0RG0LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE1RA_0LB0RF_0LG0RG_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_21 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0LE_0RB1LF_0LA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_0RE0RE_0LB1RF_0RA0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_22 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB1RE_1RA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB1LE_1LA1LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_23 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LA_1LE0RC_1LA1LF_0LD0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RA_1RE0LC_1RA1RF_0RD0LA_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_174_24 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LE_1RE0RF_1LC1LB_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0RE_1LE0LF_1RC1RB_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
