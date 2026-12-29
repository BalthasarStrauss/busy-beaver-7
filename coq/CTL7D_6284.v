(* CTL7D_6284.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6284) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_00 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB0RD_1LF0RD_1LG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB0LD_1RF0LD_1RG1RB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LE1RA_0RB0RD_0LC1LC_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RE1LA_0LB0LD_0RC1RC_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_02 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LC1RA_1LE---_0RG0RF_1LG0RE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RC1LA_1RE---_0LG0LF_1RG0LE_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_03 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0LA1LF_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0RA1RF_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_04 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA0LB_---0LE_0RG1RF_1LG1RA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA0RB_---0RE_0LG1LF_1RG1LA_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_05 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LA_1LF1RA_1RF0RE_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RA_1RF1LA_1LF0LE_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LF_0LC1RA_1LC0RE_0RA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RF_0RC1LA_1RC0LE_0LA1RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_07 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1LG_1LE1LA_1LC1RA_1RC0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1RG_1RE1RA_1RC1LA_1LC0LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_0LE0LB_1RF0RF_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0RD1RC_0RE0RB_1LF0LF_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6284_09 : ~halts (TM_from_str "1RB1RG_0RC1LC_1LD0RF_1LE0LB_1LB0LD_---1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1RD0LF_1RE0RB_1RB0RD_---1LG_1RD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
