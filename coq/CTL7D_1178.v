(* CTL7D_1178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_00 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA0LF_---0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA0RF_---0LG_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_01 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_---0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_---0LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1178_02 : ~halts (TM_from_str "1RB1LF_0LB1LC_1LA0RD_1RC0LE_1LD0RG_1RE---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_1RA0LD_1LC0RE_1RD0LG_1LE---_0RA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LF_1LE1RA_0LA---_1RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RF_1RE1LA_0RA---_1LA0RG_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE0RE_1LA0LA_1RA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE0LE_1RA0RA_1LA0RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1RE0RF_1LA1LA_1LA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1LE0LF_1RA1RA_1RA0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LD_1LE1RB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RD_1RE1LB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_07 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RG_1LE0RE_1LA0LA_0LE0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LG_1RE0LE_1RA0RA_0RE0LA_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RE_---1LA_1RF1RB_1LA0RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LE_---1RA_1LF1LB_1RA0LG_0LC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_09 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD0LD_1LE1RE_0LG0LA_1LA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD0RD_1RE1LE_0RG0RA_1RA1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD0LG_1LE1RE_0LG0LA_1LA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD0RG_1RE1LE_0RG0RA_1RA1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_11 : ~halts (TM_from_str "1RB1LF_0LC---_0LF1LD_1RE0RG_1RA0RF_1RD1LF_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0RF1RD_1LE0LG_1LA0LF_1LD1RF_0RB1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_12 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1LC_1RE1RF_0RF0LE_0RG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RD1RC_1LE1LF_0LF0RE_0LG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1178_13 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RE_1LF0RG_0LA0LB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LE_1RF0LG_0RA0RB_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_14 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1LD_1RE0LG_1LA0RC_1LD1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LE1RD_1LE0RG_1RA0LC_1RD1RA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_15 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RC1RD_1RE---_1LB0RG_0LE1LE_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1LC1LD_1LE---_1RB0LG_0RE1RE_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_16 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RE1RD_0RC0LB_1LA1RG_0LA1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1LE1LD_0LC0RB_1RA1LG_0RA1LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_17 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RC0RD_1LE1RD_1LA1LG_1LB0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RB_1LC0LD_1RE1LD_1RA1RG_1RB0RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1178_18 : ~halts (TM_from_str "1RB1LF_0LC0LD_---1LA_1RE0RD_0RF0LG_0LA1RD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RD_---1RA_1LE0LD_0LF0RG_0RA1LD_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1178_19 : ~halts (TM_from_str "1RB1LF_0LC0LE_1RA0RD_1LB0RE_1RG0LA_1RD1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RE_1LA0LD_1RB0LE_1LG0RA_1LD1RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_20 : ~halts (TM_from_str "1RB1LF_0LC0LF_1LE0RD_1LB---_0RA0RF_1RE0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_1RE0LD_1RB---_0LA0LF_1LE0RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_21 : ~halts (TM_from_str "1RB1LF_0LC0LF_1LE0RD_1LB---_0RA0RF_1RE0LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_1RE0LD_1RB---_0LA0LF_1LE0RG_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_22 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RE0LD_0RE0RC_1LB0RF_1LA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_1LE0RD_0LE0LC_1RB0LF_1RA0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_23 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RG1LD_0LE0LF_1RA0LB_0LA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_1LG1RD_0RE0RF_1LA0RB_0RA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1178_24 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
