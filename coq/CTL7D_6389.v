(* CTL7D_6389.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6389) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RD_1LE1RC_1LF1RD_---1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LD_1RE1LC_1RF1LD_---1RG_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LD_1RE0LG_1LF0LF_0RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RD_1LE0RG_1RF0RF_0LB1RA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_02 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RG_1LA1RD_1LB0LF_1RE---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_0RD0LG_1RA1LD_1RB0RF_1LE---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LA_0LD0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RA_0RD0RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6389_04 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_0LD1RE_1LA1LG_1RC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_0RD1LE_1RA1RG_1LC0RA_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_05 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1LC_0LE1RB_1LF---_0LB0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1RC_0RE1LB_1RF---_0RB0LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF0LD_0RA1LG_0RB0LC_1RA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LF0RD_0LA1RG_0LB0RC_1LA1RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_07 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_0RE0LE_0RF0LD_1RA1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD1LG_0LE0RE_0LF0RD_1LA1RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RC1RD_1RA0LE_1RC1LD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LD1LE_0LB1LA_0RB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RD1RE_0RB1RA_0LB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1RD_1RE0LB_1LD0RF_1LC1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1LD_1LE0RB_1RD0LF_1RC1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_11 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA1LA_---0RE_1RB0RF_1RE0RG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA1RA_---0LE_1LB0LF_1LE0LG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RD_1LE0RD_1LF1RC_0LE0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LD_1RE0LD_1RF1LC_0RE0RA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0LB_1LE1RD_1LF1LB_0LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD0RB_1RE1LD_1RF1RB_0RA---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_14 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LD0LE_1RF1LE_1LA0RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RD0RE_1LF1RE_1RA0LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0RC_1LE0RA_1LF0LB_0LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0LC_1RE0LA_1RF0RB_0RA0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_16 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE0RG_1LA0LA_1LC0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE0LG_1RA0RA_1RC0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_17 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE1RG_1LA0LA_1LC0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE1LG_1RA0RA_1RC0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_18 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD0RD_1LE1RD_0LB1LF_0LA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1LD0LD_1RE1LD_0RB1RF_0RA0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RE1LD_0LC0RF_1RB1LG_---1RA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LE1RD_0RC0LF_1LB1RG_---1LA_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_20 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LG_0LG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RG_0RG---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6389_21 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LE1LD_1LB0LG_0RA1LF_1LA1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RE1RD_1RB0RG_0LA1RF_1RA1RC_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_22 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RE---_0RF0RE_1RG0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LE---_0LF0LE_1LG0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_23 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_1LE0RA_0LG0LF_1LE0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_1RA0RB_1RE0LA_0RG0RF_1RE0RB_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6389_24 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RF0LD_1LE1RA_1RA0LG_---1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0LF0RD_1RE1LA_1LA0RG_---1LB_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
