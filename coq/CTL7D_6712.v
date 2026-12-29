(* CTL7D_6712.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6712) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_00 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD1RC_1LF0RE_0RG1RD_1LB0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD1LC_1RF0LE_0LG1LD_1RB0RC_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_01 : ~halts (TM_from_str "1RB1RC_0LC1RC_0RA1RD_1LC0RE_1LF0RG_0LF0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LC_0LA1LD_1RC0LE_1RF0LG_0RF0RD_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_02 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0RG1LF_0LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0LG1RF_0RE1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1LG_0RD0LF_1LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1RG_0LD0RF_1RE1RF_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RF1LE_1LB1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LF1RE_1RB1RD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_05 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0RA_1LB1RG_---0LF_1LB1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0LA_1RB1LG_---0RF_1RB1RF_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_06 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF1LD_---0RE_1RA0LF_1LG0RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF1RD_---0LE_1LA0RF_1RG0LB_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_07 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_---1LE_1LA0LE_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_---1RE_1RA0RE_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_08 : ~halts (TM_from_str "1RB1RC_1LA0RG_---0RD_1RE1LA_1LF1LE_1RG0LE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---0LD_1LE1RA_1RF1RE_1LG0RE_0LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RE0LD_1LC1LD_1RG0RF_0RA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LE0RD_1RC1RD_1LG0LF_0LA0RG_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_10 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1RD_1LC0RE_1LF0RB_0LF0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1LD_1RC0LE_1RF0LB_0RF0RD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1RD_1LC0RE_1LF0RD_0LF0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1LD_1RC0LE_1RF0LD_0RF0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_12 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_13 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG0RF_---1RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG0LF_---1LB_0RC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_14 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0RF_1RA---_0LF0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0LF_1LA---_0RF0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_15 : ~halts (TM_from_str "1RB1RD_1RC0LG_1RD0LE_1LE1RA_0LB1LF_0LB1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1LD0RE_1RE1LA_0RB1RF_0RB1RC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_16 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0RG_1RF0LE_0RG0LD_0LG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD0LG_1LF0RE_0LG0RD_0RG---_1RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_17 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD---_1RE0RE_1RF0LB_1LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0LD---_1LE0LE_1LF0RB_1RG0RG_0RA1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_18 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1RD_1LE0LF_1RF1LB_1LC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1LD_1RE0RF_1LF1RB_1RC0LA_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_19 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD1LA_0LA0LG_1LF---_1LG0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD1RA_0RA0RG_1RF---_1RG0RF_1RD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_20 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1LB_---0RA_0LD1RF_1RA1LD_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD1RB_---0LA_0RD1LF_1LA1RD_0RE1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LE0LD_1LB1RF_1RF0RA_1LC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RE0RD_1RB1LF_1LF0LA_1RC1LG_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6712_22 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE0LD_0LB0RE_0RA0LF_1RA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0RE0RD_0RB0LE_0LA0RF_1LA1RG_1LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_23 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA0LD_0LB1LG_1RC0RA_0LE---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA0RD_0RB1RG_1LC0LA_0RE---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6712_24 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LF0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RF0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
