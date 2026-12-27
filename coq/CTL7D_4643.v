(* CTL7D_4643.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4643) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_00 : ~halts (TM_from_str "1RB1RG_0LB0RC_1LD1RB_1LE1RA_1LF0LD_0RA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1RD1LB_1RE1LA_1RF0RD_0LA1RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_01 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1LD_1RE0LC_1RA1LF_1RG1LC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RE1RD_1LE0RC_1LA1RF_1LG1RC_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_02 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RB_1LE0LF_0RF1LD_1RD1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LB_1RE0RF_0LF1RD_1LD1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RG1LE_1RE1LF_1LC0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LG1RE_1LE1RF_1RC0RD_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1LG0RE_1RD0LF_1LE0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1RG0LE_1LD0RF_1RE0RE_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RE_0RB0LD_1LF1LE_1RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LE_0LB0RD_1RF1RE_1LB1LF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0RD_1RE---_0LF1LA_1LE1RG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0LD_1LE---_0RF1RA_1RE1LG_1RF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4643_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RC_1LF1LE_1RG0RF_0LD1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LC_1RF1RE_1LG0LF_0RD1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
