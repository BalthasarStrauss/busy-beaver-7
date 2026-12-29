(* CTL7D_115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_115_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE1LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_23 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_24 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
