(* CTL7D_1604.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1604) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_00 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RG0LD_1LA0LG_1LD1RF_0RA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LG0RD_1RA0RG_1RD1LF_0LA---_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_---1LD_1RE0LG_0RA1LB_1RE1RA_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_---1RD_1LE0RG_0LA1RB_1LE1LA_0RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0RD_1LE1RD_0RA0LB_1RD1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0LD_1RE1LD_0LA0RB_1LD1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0RD_1LE1RD_0RA0LB_1RG1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0LD_1RE1LD_0LA0RB_1LG1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1604_04 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_0RB0LB_1RA1RD_0LC0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_0LB0RB_1LA1LD_0RC0RG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_05 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RE1RC_1RA0RG_0LC0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LE1LC_1LA0LG_0RC0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_06 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RG1RD_0LE1RE_1LB1RC_0LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LG1LD_0RE1LE_1RB1LC_0RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_07 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_1RA0LD_0RF1RD_0RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_1LA0RD_0LF1LD_0LG0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_08 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_1RA0LD_0RF1RD_0RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_1LA0RD_0LF1LD_0LG0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_09 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_1RA0LD_0RF1RD_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_1LA0RD_0LF1LD_1LG0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_10 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LD_1RE0LC_1RB0RD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RD_1LE0RC_1LB0LD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_11 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1LB_0RE1LG_1RA0RA_0LB0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1RB_0LE1RG_1LA0LA_0RB0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LE1LD_0LE0LC_1RA0RA_0LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RE1RD_0RE0RC_1LA0LA_0RG1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_13 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LF1LD_1RA0RB_0RG0RD_1RB0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RF1RD_1LA0LB_0LG0LD_1LB0RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LB_---0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RB_---0RG_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LB_---0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RB_---0RG_0RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LB_---1LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RB_---1RG_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_17 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LB_---1LG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RB_---1RG_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LF_---0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RF_---0RG_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_19 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0LF_---0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0RF_---0RG_0RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_20 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0RE_---0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0LE_---0RG_0RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_21 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC0RE_---0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC0LE_---0RG_0RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC1LF_---0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC1RF_---0RG_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC1LF_---0LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC1RF_---0RG_0RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1604_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1LB0LB_0RC1RD_---0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1RB0RB_0LC1LD_---0RG_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
