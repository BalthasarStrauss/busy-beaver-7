(* CTL7D_6383.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6383) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_00 : ~halts (TM_from_str "1RB1RE_0LC1RB_0LF1RD_0RE---_1LC0RD_1LG1LA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LB_0RF1LD_0LE---_1RC0LD_1RG1RA_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_01 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_1LE0LG_0RE1LB_0LE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LA_1RE0RG_0LE1RB_0RE0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LC_0RE0LD_1RF0RA_1RG1RF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1RC_0LE0RD_1LF0LA_1LG1LF_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_03 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RD1LD_1LC0LE_0RA1RB_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0LD1RD_1RC0RE_0LA1LB_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE0RD_0LE1RA_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LD_0RD---_1RE0LD_0RE1LA_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_---0LD_0LE1LF_0RE1LA_1RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---0RD_0RE1RF_0LE1RA_1LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_06 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LB1RD_0RE0LF_1LB---_1LF1LA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RB1LD_0LE0RF_1RB---_1RF1RA_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_07 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_0LD1RA_0RB1LF_1LA0LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_0RD1LA_0LB1RF_1RA0RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6383_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LB1LA_1RF1RE_1LB0RE_0RG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RB1RA_1LF1LE_1RB0LE_0LG1LF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
