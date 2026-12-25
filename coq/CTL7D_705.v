(* CTL7D_705.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 705) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE---_0LF0LA_0LG1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE---_0RF0RA_0RG1RF_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LC_1RE0LG_0LF1RB_1LD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RC_1LE0RG_0RF1LB_1RD1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_705_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LD_1LE1RB_1LB0LB_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RD_1RE1LB_1RB0RB_1LG0RC_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LE1RA_1RC0LF_1LE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RE1LA_1LC0RF_1RE0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_04 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LC0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RA0RG_0LA1RF_0RC0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_05 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_06 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RC0LD_1LE0LB_1RA0LG_0RE---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0LC0RD_1RE0RB_1LA0RG_0LE---_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_07 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE0LD_0RE0LG_1LF1LB_1RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE0RD_0LE0RG_1RF1RB_1LA0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE0LD_1LA1LG_1RA0LB_0LF0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE0RD_1RA1RG_1LA0RB_0RF0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE0LD_1LC1RG_1LF0LC_1RA1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE0RD_1RC1LG_1RF0RC_1LA1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_10 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LE1LD_0LC0LG_0RF1LC_0LD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RE1RD_0RC0RG_0LF1RC_0RD1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_705_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LF1LD_1RE1LG_1LB1RE_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RF1RD_1LE1RG_1RB1LE_1RG---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_12 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_0LE0LF_0RC0LG_1RC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_0RE0RF_0LC0RG_1LC1RD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_705_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RG0LD_1LE1LE_1RA0LB_1LC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LG0RD_1RE1RE_1LA0RB_1RC---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_705_14 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RG0LD_1LE1LE_1RA0LB_1LG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LG0RD_1RE1RE_1LA0RB_1RG---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_15 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_1RE1LF_1RA1LA_1LG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_1LE1RF_1LA1RA_1RG0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_16 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RD0LB_1RG1LE_1LF---_0LC0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LD0RB_1LG1RE_1RF---_0RC0RE_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_17 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG1LD_1RE0LD_1RA0LE_0LA1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LG1RD_1LE0RD_1LA0RE_0RA1LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_18 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LE1RD_0LE1RC_1RF0LC_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1RE1LD_0RE1LC_1LF0RC_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_19 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_0LE0LF_0RB1LB_1LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_0RE0RF_0LB1RB_1RG1RE_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD0LD_1RA0LE_1RB1LE_1LB0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD0RD_1LA0RE_1LB1RE_1RB0LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_21 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD0LD_1RA0LE_1RB1LE_1LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD0RD_1LA0RE_1LB1RE_1RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_22 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RD0LD_1RE0LA_1RA---_0LE0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LD0RD_1LE0RA_1LA---_0RE0RG_1RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_23 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_0RB1LG_---0RF_1RA0LF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_0LB1RG_---0LF_1LA0RF_0RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_705_24 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1LE_1RA0LE_0RG---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_1RB1RE_1LA0RE_0LG---_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
