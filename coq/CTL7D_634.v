(* CTL7D_634.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 634) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_00 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RB1LD_1LE0LC_1RA0LD_1RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1LB1RD_1RE0RC_1LA0RD_1LG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_01 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RD1LC_0RA1LE_1LB0LF_1RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1LD1RC_0LA1RE_1RB0RF_1LG0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_02 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RG0LD_1RE1LC_0LF---_0LA1RC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1LG0RD_1LE1RC_0RF---_0RA1LC_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RE1LD_1LE0LC_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LE1RD_1RE0RC_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RE1LD_1LE1LB_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LE1RD_1RE1RB_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD0LD_1RC1LE_0LF1LD_1LA0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD0RD_1LC1RE_0RF1RD_1RA0LD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_06 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LE0RD_1LB0RA_1LF0LB_1RD0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RE0LD_1RB0LA_1RF0RB_1LD0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_634_07 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1RD_0LE---_0RA1RC_1RA0LB_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF1LD_0RE---_0LA1LC_1LA0RB_0LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_634_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1RD_0LE---_0RA1RC_1RA0LB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF1LD_0RE---_0LA1LC_1LA0RB_0LF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_09 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LG1LD_1LE0LG_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RG1RD_1RE0RG_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_10 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RF1LD_0RE0LC_1RC0LE_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LF1RD_0LE0RC_1LC0RE_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_11 : ~halts (TM_from_str "1RB0RE_0LC1LA_1LD1LB_1RA1LD_1RF0LB_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_1RD1RB_1LA1RD_1LF0RB_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_12 : ~halts (TM_from_str "1RB0RE_0LC1LA_1LD1LB_1RA1LD_1RF0LB_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_1RD1RB_1LA1RD_1LF0RB_0LD0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_13 : ~halts (TM_from_str "1RB0RE_0LC1LA_1LD1LB_1RA1LD_1RF0LB_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_1RD1RB_1LA1RD_1LF0RB_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_14 : ~halts (TM_from_str "1RB0RE_0LC1LB_0LD1LA_1RE---_1LF1RG_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_0RD1RA_1LE---_1RF1LG_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_15 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD0RB_1RE0LG_1LF1RF_1RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1RD0LB_1LE0RG_1RF1LF_1LA0RC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_634_16 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LB_1RA0RG_1RD0RF_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1LD1RB_1LA0LG_1LD0LF_1LE0RE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_17 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RE0LD_1RD1RF_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RB_1LE0RD_1LD1LF_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_18 : ~halts (TM_from_str "1RB0RE_0LC1LD_1RC0RD_1LE0RF_0LB0LG_0RA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1LC0LD_1RE0LF_0RB0RG_0LA0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_19 : ~halts (TM_from_str "1RB0RE_0LC1LE_---1LD_0RB1LD_1RF0LG_1RA1RE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RE_---1RD_0LB1RD_1LF0RG_1LA1LE_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_20 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_0RA0LG_1LB1RA_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_0LA0RG_1RB1LA_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_21 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RD1LC_---1RE_1RF0LG_1RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RE_1LD1RC_---1LE_1LF0RG_1LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_22 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RC1LD_1RA1LB_1RF1RG_1LD0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_0LC1RD_1LA1RB_1LF1LG_1RD0RC_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_23 : ~halts (TM_from_str "1RB0RE_0LC1RA_---1RD_1LE0LF_1LF0LD_1RG1RD_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_---1LD_1RE0RF_1RF0RD_1LG1LD_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_634_24 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_0LE1LD_1RF0LG_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RD1RC_0RE1RD_1LF0RG_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
