(* CTL7D_6333.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LE_1RE---_0LF1LG_1RG0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RE_1LE---_0RF1RG_1LG0LG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD0RF_1LG1LE_---0LA_1LD0RF_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RD0LF_1RG1RE_---0RA_1RD0LF_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_02 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD0RE_1LD1LA_0RF---_0LA0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD0LE_1RD1RA_0LF---_0RA0LG_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_03 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD0RA_1LE1LG_1RC1LF_0LE---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1RD0LA_1RE1RG_1LC1RF_0RE---_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LC_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0RE1RD_---0RC_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_05 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RD0RC_0RE0LG_1LF---_0LF0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0LD0LC_0LE0RG_1RF---_0RF0LA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_06 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0RA_1RE0LB_1LF0RE_1LG1LD_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG0LA_1LE0RB_1RF0LE_1RG1RD_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1LE---_0RG0RF_1RD1LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1RE---_0LG0LF_1LD1RG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LG0LD_1LE1RF_0RD1LB_0RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RG0RD_1RE1LF_0LD1RB_0LA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1LA_0RB0RD_1LC0LF_1LG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1RA_0LB0LD_1RC0RF_1RG1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD---_1LD1LA_0RF0LA_0LA0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD---_1RD1RA_0LF0RA_0RA0LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_11 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1RB_1LE0LD_1LA1LG_1LA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1LB_1RE0RD_1RA1RG_1RA0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_12 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1RC_0RB1LE_0LD0RA_1RC0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1LC_0LB1RE_0RD0LA_1LC0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_13 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD---_0LE1RA_0RD0LF_1LG0RC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD---_0RE1LA_0LD0RF_1RG0LC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_14 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RA_0LE---_0LB1LB_1LE0RF_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LA_0RE---_0RB1RB_1RE0LF_1RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6333_15 : ~halts (TM_from_str "1RB1RG_1LC---_0RA1LD_0LE1LF_0RE1RC_1RA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LA1RD_0RE1RF_0LE1LC_1LA0RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
