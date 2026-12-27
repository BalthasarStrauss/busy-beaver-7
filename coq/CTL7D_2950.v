(* CTL7D_2950.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2950) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1LF0LC_1LC1RA_1RA1LD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1RF0RC_1RC1LA_1LA1RD_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_1LB0LE_0RC1LF_1RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_1RB0RE_0LC1RF_1LB0RD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1LA_---1LE_1LE1LF_1LA1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD1RA_---1RE_1RE1RF_1RA1RD_1LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_05 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_1RF1LE_0LA0LD_1RF0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LA_1LF1RE_0RA0RD_1LF0RE_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_06 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD---_1LE0RE_1LF0LE_1LA1LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD---_1RE0LE_1RF0RE_1RA1RF_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2950_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LG_1LF0RE_---1RD_1LA0LC_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RG_1RF0LE_---1LD_1RA0RC_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
