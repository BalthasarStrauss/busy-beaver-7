(* CTL7D_6195.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6195) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_00 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0RB_0LE---_1LF1LA_0LG0RB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD0LB_0RE---_1RF1RA_0RG0LB_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_01 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RD0LB_0RE0RC_1LE1LA_0LG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1LC_0LD0RB_0LE0LC_1RE1RA_0RG0RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD0LG_1LE1LD_0RF0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD0RG_1RE1RD_0LF0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_03 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LG1LD_0LE1LB_0LF0LG_1LA---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1RG1RD_0RE1RB_0RF0RG_1RA---_0LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_04 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RC_1LE1RC_---0LF_1RC1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LC_1RE1LC_---0RF_1LC1RG_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6195_06 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LC0RD_0RC0LE_1LE0LF_1LA1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RC0LD_0LC0RE_1RE0RF_1RA1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
