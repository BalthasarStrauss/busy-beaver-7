(* CTL7D_4127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RD_1RB0LE_1LA1LF_0LD---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LD_1LB0RE_1RA1RF_0RD---_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD---_1LF1RE_0RD0RA_1LG0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD---_1RF1LE_0LD0LA_1RG0RG_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE1LE_0LA0LF_---1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE1RE_0RA0RF_---1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_03 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LF_0RF0RA_1LC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RF_0LF0LA_1RC1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4127_04 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RF0LD_1LE1LD_1LC0LE_1LA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1LF0RD_1RE1RD_1RC0RE_1RA0LC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_05 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LE_0RE---_1RA0LF_1LG1LC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_1RD0RE_0LE---_1LA0RF_1RG1RC_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_06 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LE_1RE---_1LF1LC_1LA0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD0RE_1LE---_1RF1RC_1RA0RE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_07 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RB0LD_1LB---_1RE0RF_0LG0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LB0RD_1RB---_1LE0LF_0RG0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LD_1LB1RE_---0RF_0LG0RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LE_---0LF_0RG0LA_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LG0LD_1LE0LE_1LF0LB_1RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RG0RD_1RE0RE_1RF0RB_1LA0RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_10 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RE0LD_0LC1LC_1RA0RF_1RG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LE0RD_0RC1RC_1LA0LF_1LG---_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4127_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LB_1RE0LB_1RC1RA_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD1RB_1LE0RB_1LC1LA_1LG0LD_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LA0LD_0RD1LE_1RF---_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RA0RD_0LD1RE_1LF---_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_13 : ~halts (TM_from_str "1RB0RA_1RC0LE_0RD0RA_1LE1RF_1LF0LA_0LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_0LD0LA_1RE1LF_1RF0RA_0RA0RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_14 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LA_0LE1LD_1RA---_---1LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1RA_0RE1RD_1LA---_---1RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4127_15 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RB_0LE0LA_0LF0RE_0LG---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1LB_0RE0RA_0RF0LE_0RG---_1LC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_16 : ~halts (TM_from_str "1RB0RA_1RC1LE_1RD0RA_1LD0LB_1RC0LF_0LB0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1LD0LA_1RD0RB_1LC0RF_0RB0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_17 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE0LD_1RE0LB_1RA1LC_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1RE0RD_1LE0RB_1LA1RC_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_18 : ~halts (TM_from_str "1RB0RB_1LA0LC_1LD0RF_1LE1RF_0LB1LE_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_1RD0LF_1RE1LF_0RB1RE_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_19 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LG1LA_0LF1RE_0RD---_1RG1LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RG1RA_0RF1LE_0LD---_1LG1RC_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_20 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RE0LD_0LC0LG_1RA0RC_---0RC_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LE0RD_0RC0RG_1LA0LC_---0LC_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD0LC_1LE0LG_0LF0LD_1LA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1RD0RC_1RE0RG_0RF0RD_1RA1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4127_22 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LG0LD_1RD0LE_1LF1LB_1RA1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RG0RD_1LD0RE_1RF1RB_1LA1LC_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4127_23 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC0LD_1RA0RC_1LE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LE0RD_1RC0RD_1LA0LC_1RE0LG_0RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4127_24 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_1LC0LF_1RA0RC_1LD1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_1RC0RF_1LA0LC_1RD1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
