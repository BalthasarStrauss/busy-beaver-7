(* CTL7D_6974.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6974) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_01 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RF1RD_1LB0RG_0LB0RC_0RA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LF1LD_1RB0LG_0RB0LC_0LA0RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RA_0RF0LE_1RD0LB_---0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LA_0LF0RE_1LD0RB_---0LG_1RB1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_03 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RG1RA_1LE0RF_1LE1LA_---0RB_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LG1LA_1RE0LF_1RE1RA_---0LB_0RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_04 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LG1RA_1LD0RE_---0RF_0RG0LB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RG1LA_1RD0LE_---0LF_0LG0RB_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RE_1LE1RA_1LF1RE_0LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LE_1RE1LA_1RF1LE_0RG0RB_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_06 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_0LD0RF_0RC0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_0RD0LF_0LC0RG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RE---_0RA1RF_0RB1RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LE---_0LA1LF_0LB1LG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_08 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_1RG1LB_1LF1RD_1LC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_1LG1RB_1RF1LD_1RC1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RG0LD_1LE0LE_1RA1LD_0RC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LG0RD_1RE0RE_1LA1RD_0LC1LD_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_10 : ~halts (TM_from_str "1RB1RF_0RC0LA_0RD1RG_0RE0LE_1LE1LA_1RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_0LD1LG_0LE0RE_1RE1RA_1LB0LG_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6974_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RE_1LE0LF_1RF0LD_1LE1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0LE_1RE0RF_1LF0RD_1RE1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6974_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LA_1RE0RD_1LF0LC_1LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RA_1LE0LD_1RF0RC_1RA0RE_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
