(* CTL7D_270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_1LA0LD_1LF0LB_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_1RA0RD_1RF0RB_0RC1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RE_---0LC_0LF0RC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LE_---0RC_0RF0LC_0RG0RF_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_03 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE0RF_1LC1RA_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE0LF_1RC1LA_0RG---_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LA1RF_0LG0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RE0RC_1RA1LF_0RG0RF_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_05 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD1LC_1RE0RE_1LA0RF_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1LD1RC_1LE0LE_1RA0LF_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_06 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RG_1RF0LE_1LA1LA_1RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LG_1LF0RE_1RA1RA_1LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_07 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1LA_0LE0LA_1RF1LE_1RE1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1RA_0RE0RA_1LF1RE_1LE1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_08 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RG_1RF0LE_1LA1LA_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LG_1LF0RE_1RA1RA_1LA0RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_09 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RG_1RF0LE_1LA1LA_1RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LG_1LF0RE_1RA1RA_1LA0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_10 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RG_1RF0LE_1LA1LA_1RA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LG_1LF0RE_1RA1RA_1LA0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_11 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0LE_1RA1LA_0RF1LE_1LC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0RD0RE_1LA1RA_0LF1RE_1RC0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_12 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0LE_1RA1LA_0RF1LE_1LC1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0RD0RE_1LA1RA_0LF1RE_1RC1LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_13 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_0LF0RG_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LF_0RF0LG_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_14 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LE_0LE1LD_1RF0LG_1RB0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RE_0RE1RD_1LF0RG_1LB0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LC1LG_1RB0RF_1RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_1RC1RG_1LB0LF_1LB---_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_0RF1LA_0LA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_0LF1RA_0RA0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_0RF1LA_1LE0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_0LF1RA_1RE0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_18 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LA_1LB---_1RA0LF_1LG0RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RA_1RB---_1LA0RF_1RG0LF_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_19 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LA_1LC1RG_0RF1LB_0LB1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RA_1RC1LG_0LF1RB_0RB1LA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_20 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LC_1LE0RF_---0LA_1RG0LB_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RC_1RE0LF_---0RA_1LG0RB_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_21 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD0RA_0LE0LG_1LF1LD_1RA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD0LA_0RE0RG_1RF1RD_1LA0RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_1RD0LE_1LA1LA_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RD_1LD0RE_1RA1RA_1LG---_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_270_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_1RA1LE_---0LD_1LD0RG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RG_1LA1RE_---0RD_1RD0LG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_270_24 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RC_1RG0LE_1LA1LA_1LD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LC_1LG0RE_1RA1RA_1RD---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
