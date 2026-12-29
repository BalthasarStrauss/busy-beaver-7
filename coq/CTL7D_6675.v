(* CTL7D_6675.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6675) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RC1RF_1LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LC1LF_1RB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6675_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0RD_1RC1RD_1RG1LF_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0LD_1LC1LD_1LG1RF_0RC0RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG1RD_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6675_03 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LD_1LA1LC_1RA0LF_0RG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0RD1RD_1RA1RC_1LA0RF_0LG0RD_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_04 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RG0LD_0LE0LC_1RF1LG_0RC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LG0RD_0RE0RC_1LF1RG_0LC---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA1LD_0RE1LF_1RA1RE_0LC0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA1RD_0LE1RF_1LA1LE_0RC0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1LE0LB_1LF1RG_0RA1RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---1RD_1RE0RB_1RF1LG_0LA1LB_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_07 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_1RB0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_1LB0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_08 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD0RB_1LA0LD_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RD0LB_1RA0RD_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_09 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1LB_0RE0LB_1LB0RA_0RB1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1RB_0LE0RB_1RB0LA_0LB1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RA_1LE1LD_1RC0LF_0LD0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LA_1RE1RD_1LC0RF_0RD0LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6675_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_---1LB_0RA0LG_1RA0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0LD_---1RB_0LA0RG_1LA0RB_0RD0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6675_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0RB_1LB1LE_1LF0LF_0LD0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD0LB_1RB1RE_1RF0RF_0RD0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
