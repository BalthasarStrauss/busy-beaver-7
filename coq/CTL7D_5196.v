(* CTL7D_5196.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5196) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5196_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0RE0LE_0LF1LA_0RA1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_0LE0RE_0RF1RA_0LA1RG_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LE_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RE_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LD_0LE0RC_1RD1LA_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RD_0RE0LC_1LD1RA_1LG---_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LA_0RE1LG_0RF1RE_1RB0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RA_0LE1RG_0LF1LE_1LB0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5196_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LF_1RE1LG_1RB---_0RG0RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0RF_1LE1RG_1LB---_0LG0LE_0LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1RA0LC_1RF0RA_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1LA0RC_1LF0LA_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RG0LD_1RE0LF_1RB---_0LA0RC_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LG0RD_1LE0RF_1LB---_0RA0LC_0LF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1LE1LC_1RF0LA_---0RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1RE1RC_1LF0RA_---0LG_0RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_10 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RG_1LA0LD_1RF0RE_0RD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LG_1RA0RD_1LF0LE_0LD1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0LG_1LA0RE_1RF---_0RC1RD_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD0RG_1RA0LE_1LF---_0LC1LD_1RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0LF_1RE1RG_1RF0RA_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD0RF_1LE1LG_1LF0LA_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_13 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD0RE_1LA0LD_1RC1RF_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD0LE_1RA0RD_1LC1LF_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LA_1RA1LD_0RF0RG_0LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RA_1LA1RD_0LF0LG_0RB1LA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RB_1LE1LE_0LA1LC_0RG0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LB_1RE1RE_0RA1RC_0LG0RC_0RC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1LC_0LC1RD_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1RC_0RC1LD_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RE_0LC1LE_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LE_0RC1RE_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_18 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RF_1LE---_1LB0LB_0RC1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1LF_1RE---_1RB0RB_0LC1LG_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_19 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1RF_1LE---_1LB0LB_1LF1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1LF_1RE---_1RB0RB_1RF1LG_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5196_20 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RB_1LB0RA_1LF0RG_0LB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LB_1RB0LA_1RF0LG_0RB0RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1RB0LF_1LC1RG_0RE0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1LB0RF_1RC1LG_0LE0RB_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_22 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LA_1LE0LD_1RE1LC_---0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RA_1RE0RD_1LE1RC_---0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5196_23 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RA_1LA0LF_0LB0LB_0LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LA_1RA0RF_0RB0RB_0RD1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5196_24 : ~halts (TM_from_str "1RB0LD_1LC---_1LA1RC_1LF0RE_1RD1RC_0LA0LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RA1LC_1RF0LE_1LD1LC_0RA0RG_1LC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
