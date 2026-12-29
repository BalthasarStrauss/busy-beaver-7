(* CTL7D_6611.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6611) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6611_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD---_0RE0LF_0LF1RA_1LD1LF_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD---_0LE0RF_0RF1LA_1RD1RF_1LE1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE1LG_0LC0RC_0RA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE1RG_0RC0LC_0LA0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_02 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LF1LD_0RE0RB_---1RD_1LG0LC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RF1RD_0LE0LB_---1LD_1RG0RC_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_03 : ~halts (TM_from_str "1RB1RC_0RC0LE_0LD0RG_1LE0LG_0RF0LC_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_0RD0LG_1RE0RG_0LF0RC_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_04 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF1LD_1RA0RE_---0LF_1LG0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF1RD_1LA0LE_---0RF_1RG0LD_1RA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6611_05 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RE0LD_1LC0LF_0RF1RE_1RD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1LE0RD_1RC0RF_0LF1LE_1LD0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_06 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RD1LB_1RA---_0RF0LC_1RG0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_0LD1RB_1LA---_0LF0RC_1LG0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6611_07 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LC1LD_1RF0LG_0LC1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RC1RD_1LF0RG_0RC1RG_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0LE1LC_1RA0RA_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF0RD_0RE1RC_1LA0LA_1RA0RD_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6611_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD---_0RB1LE_1LF0RA_1LD0LF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD---_0LB1RE_1RF0LA_1RD0RF_1RD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE0RD_1LB1RE_1RA0LB_1RE0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RE0LD_1RB1LE_1LA0RB_1LE0LD_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_11 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD0RD_1LE0LF_0RA1LF_1LD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD0LD_1RE0RF_0LA1RF_1RD1LB_---0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LE1LG_1RF---_1RC0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LB0RD_0RE1RG_1LF---_1LC0RC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD---_0RE0LB_1LE1RA_1LD0LA_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD---_0LE0RB_1RE1LA_1RD0RA_0RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6611_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RF_1RF1LD_1RA0LD_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD---_1RE0LF_1LF1RD_1LA0RD_0LE0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_15 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_1LE0RA_1LF1RF_0LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0RF_1RE0LA_1RF1LF_0RA0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_16 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RE_1LE0LB_0LF1LE_0LA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0LE_1RE0RB_0RF1RE_0RA1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_17 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0RD_---0LE_1LF0RC_1LA0LF_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0LD_---0RE_1RF0LC_1RA0RF_0LE1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RD_0LE0RC_1RF0LD_1RB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LD_0RE0LC_1LF0RD_1LB1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LB_0RA0RE_1RF1RD_1RD1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RB_0LA0LE_1LF1LD_1LD1LF_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6611_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1RE1RB_0RF0RE_1LG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LE_1RG0LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
