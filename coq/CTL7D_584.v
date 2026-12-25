(* CTL7D_584.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 584) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_00 : ~halts (TM_from_str "1RB0RD_0RC0LF_1RD0LG_0LE0RA_0RB1LF_1LB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1LD0RG_0RE0LA_0LB1RF_1RB0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_01 : ~halts (TM_from_str "1RB0RD_0RC0LG_0LD1LF_1RE1RA_1LC---_1RA1LB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RG_0RD1RF_1LE1LA_1RC---_1LA1RB_0RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_02 : ~halts (TM_from_str "1RB0RD_0RC0RA_0LD1RG_1RE0LE_1LF1LE_1RB1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_0RD1LG_1LE0RE_1RF1RE_1LB1RD_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_03 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD---_0LE0LF_0LA1RC_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD---_0RE0RF_0RA1LC_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_04 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD---_1RE1LA_1RA0LF_1LG1LF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD---_1LE1RA_1LA0RF_1RG1RF_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_05 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0LE_1LE0LG_1RF0LC_0RC0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD0RE_1RE0RG_1LF0RC_0LC0LB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_06 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0LF_1LE0LG_1RF0LC_1RB0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD0RF_1RE0RG_1LF0RC_1LB0LB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_07 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD0RE_0LD0LE_1RF1RB_1LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD0LE_0RD0RE_1LF1LB_1RG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_08 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1RC_0LE0LF_1LA0RC_1LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1LC_0RE0RF_1RA0LC_1RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_09 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RG_0LE1LF_1LA0LE_0LD1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LG_0RE1RF_1RA0RE_0RD1RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_10 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LC1RD_0RF1LE_1LA0LE_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1RC1LD_0LF1RE_1RA0RE_0RA0RG_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_584_11 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0LC_1LE1LF_1RG1RA_0LC0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD0RC_1RE1RF_1LG1LA_0RC0RF_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_12 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LD---_1RE0RF_1RA0LF_1LE1LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LD_1RD---_1LE0LF_1LA0RF_1RE1RG_0RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_13 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LD_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_14 : ~halts (TM_from_str "1RB0RD_0RC0RD_1RD0LE_0LD1LC_1RF1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LD_1LD0RE_0RD1RC_1LF1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_15 : ~halts (TM_from_str "1RB0RD_0RC0RE_0LD1LF_1LE0LF_1RA0LE_1LF0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_0RD1RF_1RE0RF_1LA0RE_1RF0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_16 : ~halts (TM_from_str "1RB0RD_0RC0RF_0RD---_1RE0RF_1LF0RA_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0LD---_1LE0LF_1RF0LA_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_17 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LE_0LE0RE_1RF0LC_0RA1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RE_0RE0LE_1LF0RC_0LA1RG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_18 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LG_0LE0RG_1RF0LC_0RA---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RG_0RE0LG_1LF0RC_0LA---_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_19 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1RF_1LE1RC_1RG0LF_1RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1LF_1RE1LC_1LG0RF_1LB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_584_20 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LD_1LC0LE_0LF1RE_1LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RD_1RC0RE_0RF1LE_1RC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_584_21 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA0LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_584_22 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA0LG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_584_23 : ~halts (TM_from_str "1RB0RD_0RC0RG_0LD1LC_1LE0LB_0RF0LC_1RA1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_0RD1RC_1RE0RB_0LF0RC_1LA1LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_584_24 : ~halts (TM_from_str "1RB0RD_0RC1LA_0LD1RG_1LE0LB_1RF0LF_1LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_0RD1LG_1RE0RB_1LF0RF_1RD0LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
