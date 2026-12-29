(* CTL7D_6168.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6168) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_00 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LD_1LD1LB_1RG1LF_0RC0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0RD_1RD1RB_1LG1RF_0LC0LF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE1LD_1LC0LC_0RA1RB_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0LE1RD_1RC0RC_0LA1LB_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD1LB_---0RE_1RA1LE_0RG1LD_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD1RB_---0LE_1LA1RE_0LG1RD_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA1LD_1LE0LD_0RF0RG_---0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA1RD_1RE0RD_0LF0LG_---0LG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB1LD_1RD1RE_0RG1RA_1LG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RB1RD_1LD1LE_0LG1LA_1RG---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_1RB1LE_0LG0RF_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LE1RD_1LB1RE_0RG0LF_1LA0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_06 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1RB_1LE0LD_0RB1LG_1LA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1LB_1RE0RD_0LB1RG_1RA0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_07 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LC_0LE0RB_0LF0LE_0RG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RC_0RE0LB_0RF0RE_0LG1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6168_08 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD1LC_1LE0RF_0LF---_0RA1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD1RC_1RE0LF_0RF---_0LA1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
