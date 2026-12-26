(* CTL7D_1601.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1601) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_00 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RA0LD_1LC0LF_1RC1RG_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1LA0RD_1RC0RF_1LC1LG_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_01 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RA0RD_1LF0LE_1LF0RG_1LB0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1LA0LD_1RF0RE_1RF0LG_1RB0LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_02 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LG1LD_1RA0LB_0RG1RF_1RG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RG1RD_1LA0RB_0LG1LF_1LG---_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_03 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1LD_1LB0LA_1RG1RF_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1RD_1RB0RA_1LG1LF_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1601_04 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1LD_1LB1LG_1RC0RF_---1RC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1RD_1RB1RG_1LC0LF_---1LC_1LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_05 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RD0LC_1LA1RD_1RB1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LD0RC_1RA1LD_1LB1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1601_06 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD0RD_0RA1LB_0RF1RA_0RG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1RD0LD_0LA1RB_0LF1LA_0LG---_1LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1601_07 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD1LC_0RA1LB_0RF1RA_0RG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1RD1RC_0LA1RB_0LF1LA_0LG---_1LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_0LB0LG_1LA1RF_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_0RB0RG_1RA1LF_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_09 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_0LB0LG_1RF---_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_0RB0RG_1LF---_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_10 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_0LB0LG_1RF0RB_1LA1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_0RB0RG_1LF0LB_1RA1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_11 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_0LB0LG_1RF1RA_0RB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_0RB0RG_1LF1LA_0LB1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_12 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_0LB0LG_1RF1RC_0RB0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_0RB0RG_1LF1LC_0LB0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_13 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_1LB0LG_1LA1RF_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_1RB0RG_1RA1LF_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_14 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_1LB0LG_1RF0LA_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_1RB0RG_1LF0RA_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_15 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_1LB0LG_1RF1RF_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_1RB0RG_1LF1LF_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_16 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0LD_1RE0LG_1RF---_0RB1RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0RD_1LE0RG_1LF---_0LB1LA_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_17 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_18 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_19 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_20 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_0RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_21 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_23 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1601_24 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA1LD_1RB0LC_1RF0RG_0RB---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA1RD_1LB0RC_1LF0LG_0LB---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
