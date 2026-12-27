(* CTL7D_3476.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3476) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RA_1LG0LE_1LB1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LA_1RG0RE_1RB1RF_1RG---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_01 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RF1LD_0LE1LA_1LB0LD_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_0LF1RD_0RE1RA_1RB0RD_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_02 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LE_0RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RE_0LD0LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_03 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LF_0RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RF_0LD0LG_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_---1LD_1RA1LE_1LF1LA_0RG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_---1RD_1LA1RE_1RF1RA_0LG0RE_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LA1LD_0LC0LE_1LD0RF_1LE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RA1RD_0RC0RE_1RD0LF_1RE1LG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_06 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RF1LD_1RE1LB_---1RF_1RA0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_0LF1RD_1LE1RB_---1LF_1LA0RG_0RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_07 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1RC_1LE0LA_1LF1LB_0LG0LA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1LC_1RE0RA_1RF1RB_0RG0RA_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_08 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD1LC_1RA0LA_0RF1RG_---1RA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD1RC_1LA0RA_0LF1LG_---1LA_1LB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_09 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LF_1LG0LA_1RC0LC_---0RD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RF_1RG0RA_1LC0RC_---0LD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_10 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_11 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0LB_1RA1RD_1RF0RC_0LF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0RB_1LA1LD_1LF0LC_0RF1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE0LF_1RA0LE_1LG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1LE0RF_1LA0RE_1RG---_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RG0LD_1RE0LC_1LF---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LG0RD_1LE0RC_1RF---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LG0LD_1LE0LF_1RA1LE_1RC1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RG0RD_1RE0RF_1LA1RE_1LC1RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_15 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA1LD_1LB0LF_0LA1RF_1RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA1RD_1RB0RF_0RA1LF_1LG0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE0RD_1RF1LB_0RF0LC_---1RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RE0LD_1LF1RB_0LF0RC_---1LA_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_1LA0LG_0LA0LF_0RA---_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_1RA0RG_0RA0RF_0LA---_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_18 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0RB1LE_0LD1RC_0LF0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0LB1RE_0RD1LC_0RF0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_19 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_1LB0LC_0LD0RF_---0RC_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_1RB0RC_0RD0LF_---0LC_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_20 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1LE_1RF1LC_1LF0LD_1RG1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1RE_1LF1RC_1RF0RD_1LG1RD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3476_21 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1RE_1RG0RF_1LF1LB_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_---1LE_1LG0LF_1RF1RB_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_22 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RB_0RE1RG_1LE0LB_1LB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LB_0LE1LG_1RE0RB_1RB0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_23 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LC1LD_1LA0LA_1LF1RB_1LG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RC1RD_1RA0RA_1RF1LB_1RG---_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3476_24 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1LE_1LE0LC_1RF0RG_0LF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD1RE_1RE0RC_1LF0LG_0RF0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
