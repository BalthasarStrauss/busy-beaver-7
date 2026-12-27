(* CTL7D_5279.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5279) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5279_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE0LD_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE0RD_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LB_0RA1RA_1LG1RE_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RB_0LA1LA_1RG1LE_0LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LA0RB_1RD0RG_1LG---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RA0LB_1LD0LG_1RG---_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0RD_1RG1RC_1LF1RA_0LB1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0LD_1LG1LC_1RF1LA_0RB1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5279_04 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LF1RD_1RA1RE_0LA0RG_1RC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_1RF1LD_1LA1LE_0RA0LG_1LC0RB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5279_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF0LD_1LE0RG_0LC0LA_1RB---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF0RD_1RE0LG_0RC0RA_1LB---_1LD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE1LD_1LC0LC_0RA0LE_0RA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE1RD_1RC0RC_0LA0RE_0LA1RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_07 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_0LF0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LA_0RF0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_08 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RG_0RC1LE_0RA0LB_0LD---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LG_0LC1RE_0LA0RB_0RD---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_09 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RD1LA_0RE0RD_1RF1RC_1LE0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LD1RA_0LE0LD_1LF1LC_1RE0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RG_1LE---_1LA1LC_0RD0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LG_1RE---_1RA1RC_0LD0LA_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD0LA_1RE1RE_1LB1LC_1LG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD0RA_1LE1LE_1RB1RC_1RG---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_12 : ~halts (TM_from_str "1RB0LG_1LC---_1LF0RD_1RC1RE_0RC0LA_1LD0LB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RF0LD_1LC1LE_0LC0RA_1RD0RB_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_13 : ~halts (TM_from_str "1RB0LG_1LC0LE_---0LD_0RE0LB_1LA1LF_1RG0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_---0RD_0LE0RB_1RA1RF_1LG0LA_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_0RE0RA_1LC0RB_0RD0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_0LE0LA_1RC0LB_0LD0LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_1LF0LE_1LF1LD_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_1RF0RE_1RF1RD_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_16 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD0LE_1RF1LC_0LB1LA_0RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD0RE_1LF1RC_0RB1RA_0LB1LA_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5279_17 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RF_0LE1LD_0RB1LC_---0RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LF_0RE1RD_0LB1RC_---0LA_1RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_18 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LF_1LC1LE_---1LA_1RD1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RF_1RC1RE_---1RA_1LD1RG_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LE1LD_0RE1LG_1RA1LF_0RG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RE1RD_0LE1RG_1LA1RF_0LG0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_20 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0RD1RE_1RA0RB_1LG1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_1RE1RD_0LD1LE_1LA0LB_1RG1RB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_21 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_1LE0LA_1LB1LD_---0RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LF0RD_1RE0RA_1RB1RD_---0LG_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_22 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LA_1RF0LE_1LD0LC_0LC1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD0RA_1LF0RE_1RD0RC_0RC1LG_0LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_23 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RE1RD_1LE1LF_1RA0LD_0LE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_0LE1LD_1RE1RF_1LA0RD_0RE1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5279_24 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD1RA_1LE1RG_1LF0LE_0RC0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_0RD1LA_1RE1LG_1RF0RE_0LC0RF_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
