(* CTL7D_817.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 817) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_00 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD1LG_0LE1LD_0RA1LF_0LE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD1RG_0RE1RD_0LA1RF_0RE0RF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_01 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD1RA_0LE1LD_0RA1LF_0LE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD1LA_0RE1RD_0LA1RF_0RE0RF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_0RD0LE_1RE1RA_1LC1LF_0LC1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_0LD0RE_1LE1LA_1RC1RF_0RC1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_03 : ~halts (TM_from_str "1RB0RG_1RC1RB_0RD0LE_1RE1RA_1LC1LF_0LC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_0LD0RE_1LE1LA_1RC1RF_0RC1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_04 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0LA_---0LE_0RA0LF_1LE0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0RA_---0RE_0LA0RF_1RE0RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_05 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_---0LE_---1LF_0LA1LC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LA_---0RE_---1RF_0RA1RC_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_817_06 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RE_0RF1LC_1LG0LC_---0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LE_0LF1RC_1RG0RC_---0RE_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_07 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1LA_1LG0LE_---1LF_1LC1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1RA_1RG0RE_---1RF_1RC1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_08 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1LC_1LE0LD_1RF1RE_0LB0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1RC_1RE0RD_1LF1LE_0RB0LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_09 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_12 : ~halts (TM_from_str "1RB0RG_1RC1RB_1RD0LF_0RE0LD_1RF1RA_1LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1LD0RF_0LE0RD_1LF1LA_1RD1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_13 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RA_0LF1LE_---1LC_1RB1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0LA_0RF1RE_---1RC_1LB1RA_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_817_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB0LA_1LE1RB_1LG0LF_1LD1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RB0RA_1RE1LB_1RG0RF_1RD1RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_15 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD---_0LA0RE_1LF1RB_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0RD---_0RA0LE_1RF1LB_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_817_16 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_0RA0LE_0LC1LD_1RB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RB1LF_0LA0RE_0RC1RD_1LB0LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_17 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_1LF0LE_0LC0RA_0RB0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_1RF0RE_0RC0LA_0LB0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_18 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LF_1RG0RE_---1RF_1LC0LC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RF_1LG0LE_---1LF_1RC0RC_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_19 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LF_1RG0RE_---1RF_1LC0LC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RF_1LG0LE_---1LF_1RC0RC_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_20 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_---0LE_1LF0LE_1LB1LF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_---0RE_1RF0RE_1RB1RF_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_21 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LD_0LF---_1LB1LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_1LE0RD_0RF---_1RB1RF_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_22 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LD_1LF---_1LB1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_1LE0RD_1RF---_1RB1RF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_817_23 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LD_1LF---_1LB1LF_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_1LE0RD_1RF---_1RB1RF_1RG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_817_24 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_1LE0LF_1RG1LF_1RA1LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD---_1RE0RF_1LG1RF_1LA1RD_1RE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
