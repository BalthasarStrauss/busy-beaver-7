(* CTL7D_3961.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3961) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LF1LD_1LE0RA_1LC0RD_1RE1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RF1RD_1RE0LA_1RC0LD_1LE1RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_01 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RA0RD_1LD1LE_0LF---_0LB1LD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_1LA0LD_1RD1RE_0RF---_0RB1RD_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD0LB_1RE0RF_0RF1RA_1LB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD0RB_1LE0LF_0LF1LA_1RB1LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_0LB1LC_1RF0RE_---1RB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_0RB1RC_1LF0LE_---1LB_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RE1LD_0LC1LF_1RF---_1LB0RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LE1RD_0RC1RF_1LF---_1RB0LA_1LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_05 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE0RF_1RF0LB_1RB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE0LF_1LF0RB_1LB0LE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1RA0LC_0RF0RD_1RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB0RD_1LA0RC_0LF0LD_1LA1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1LD_0LC0RB_1LA0RB_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1RD_0RC0LB_1RA0LB_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LD_1RC0RA_0RB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RD_1LC0LA_0LB1LF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_0RE1LC_1RA0LF_1LE1RD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RC_0LE1RC_1LA0RF_1RE1LD_1LG0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_10 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_1LE0RE_0LF1LD_1LG1LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_1RE0LE_0RF1RD_1RG1RE_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_11 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RF_1RC1LE_0LF0RD_1RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LF_1LC1RE_0RF0LD_1LD1LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RD_1RF1LE_0LB0LB_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LD_1LF1RE_0RB0RB_0LG---_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_1RE0RE_1LF1LA_0RA1LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_1LE0LE_1RF1RA_0LA1RE_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LD_1LE0RF_1RB0LF_1LE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RD_1RE0LF_1LB0RF_1RE0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_15 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LC0RD_1RC1LA_0LF0LG_1LD---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RC0LD_1LC1RA_0RF0RG_1RD---_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_16 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RA_0LE---_1RD1LF_1LG0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LA_0RE---_1LD1RF_1RG0RF_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_17 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD1RA_0LE1RC_1LF1LB_0LB1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD1LA_0RE1LC_1RF1RB_0RB1RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_18 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RA_1LE0LD_0LF1LE_0RA---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LA_1RE0RD_0RF1RE_0LA---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_19 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LB_1LF0LE_1LD1LF_0RB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RB_1RF0RE_1RD1RF_0LB0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_20 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_0RF0LC_0LD0RA_1RA1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_0LF0RC_0RD0LA_1LA1LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_21 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RF_0RC0LE_1LF0LC_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LF_0LC0RE_1RF0RC_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_22 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB---_1LE0RF_1RA0LD_1LC0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RB---_1RE0LF_1LA0RD_1RC0RD_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3961_23 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LA0LD_1RE0LF_1RF---_1LG0RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RA0RD_1LE0RF_1LF---_1RG0LF_0RC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3961_24 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RA_1RE0LA_1LG1RF_1RD---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD1LA_1LE0RA_1RG1LF_1LD---_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
