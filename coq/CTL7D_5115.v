(* CTL7D_5115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_00 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_1RG1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_1LG1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_---1LD_1RA0LE_0LC0LF_0RG0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_---1RD_1LA0RE_0RC0RF_0LG0RG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LB_---1RE_1RA1LF_0RA0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LD1RB_---1LE_1LA1RF_0LA0RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LD_1LE1LB_1RF1RA_1LC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD0RD_1RE1RB_1LF1LA_1RC0LE_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1LB_0RA1RE_0RF1RE_1RD0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD1RB_0LA1LE_0LF1LE_1LD0RC_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_05 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD0LC_1RE1LD_1RF0LC_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RD0RC_1LE1RD_1LF0RC_0LG---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_06 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1LE_0RG0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1RE_0LG0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_07 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD1LC_0RE1LE_1LB0RF_1RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1RD1RC_0LE1RE_1RB0LF_1LG1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LF1LD_1RE0RF_1RA0LE_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0RF1RD_1LE0LF_1LA0RE_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LE---_1LB0RF_1LA0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RE---_1RB0LF_1RA0RG_0LB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LE1LC_1RF1LG_---1RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1RE1RC_1LF1RG_---1LG_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_0LE1LG_1RF0LB_0RB0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_0RE1RG_1LF0RB_0LB0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RA0LD_1LB1LG_1LA1LF_1RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LA0RD_1RB1RG_1RA1RF_1LF1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0LD_1LE1LA_1RA0LC_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RA0RD_1RE1RA_1LA0RC_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LF1LD_0LE0LA_1RF0LC_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RF1RD_0RE0RA_1LF0RC_1LA0RG_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_15 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RA0LD_0LB0LG_0RF---_1LA1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LA0RD_0RB0RG_0LF---_1RA1LG_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5115_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LE0LD_1RC1LG_1RA0RF_1RC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RE0RD_1LC1RG_1LA0LF_1LC---_1RC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_17 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_18 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RF_0LA0LE_0LG1LD_0LB---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LF_0RA0RE_0RG1RD_0RB---_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5115_19 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0RG_0LF0LA_1LD0RF_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0LG_0RF0RA_1RD0LF_1RA0RD_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_20 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0LE_---0RA_1LE0LF_1LG1LB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0RE_---0LA_1RE0RF_1RG1RB_1LB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_21 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0LF_---1LE_0RC0LA_1RA0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD0RF_---1RE_0LC0RA_1LA0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5115_22 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RA_1LD1LE_0LF1LE_0RG0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1LA_1RD1RE_0RF1RE_0LG0RE_1LC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_23 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_0LE0RA_1LB0LE_1RD---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_0RE0LA_1RB0RE_1LD---_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5115_24 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RD_0LE1LE_1LA0LC_0LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LD_0RE1RE_1RA0RC_0RA1LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
