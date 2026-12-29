(* CTL7D_6274.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6274) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD1LF_1LE0LA_0LE1RD_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0LD1RF_1RE0RA_0RE1LD_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_01 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_0RG1LA_0RF0RE_0RB---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_0LG1RA_0LF0LE_0LB---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_02 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD1LE_1LC1RF_0RG0RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD1RE_1RC1LF_0LG0LF_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6274_03 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LG_1LE0RC_---0LF_1LB0LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD0RG_1RE0LC_---0RF_1RB0RA_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_04 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA0RF_0LB0LE_1LB1RF_0RA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA0LF_0RB0RE_1RB1LF_0LA1LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE0LD_0RE0LF_1RF0LD_0RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RE0RD_0LE0RF_1LF0RD_0LB0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0LF0LA_0RC1LE_1LG0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0RF0RA_0LC1RE_1RG0LA_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_07 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1RA_1LE0LD_1RC1LE_---1RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1LA_1RE0RD_1LC1RE_---1LG_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_08 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD0RF_1LE1LB_1LA0LE_0RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_0RD0LF_1RE1RB_1RA0RE_0LG1LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_09 : ~halts (TM_from_str "1RB1RF_0RC1LE_0RD1RD_1LB1RD_1LF0LB_0LG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0LD1LD_1RB1LD_1RF0RB_0RG---_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_10 : ~halts (TM_from_str "1RB1RF_1RC1RB_1RD0RC_1LE1LF_0LD1LA_---1RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1LD0LC_1RE1RF_0RD1RA_---1LG_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6274_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LB_1LE1RA_0LF1RE_0RF1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RB_1RE1LA_0RF1LE_0LF1RC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
