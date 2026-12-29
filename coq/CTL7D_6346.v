(* CTL7D_6346.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6346) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6346_00 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LE0LD_0RD1RA_0LC1LF_---1LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RE0RD_0LD1LA_0RC1RF_---1RG_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6346_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB0RD_1LF1LA_1LG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB0LD_1RF1RA_1RG1RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6346_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RB0LD_1LE0RA_1LC0RA_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0LB0RD_1RE0LA_1RC0LA_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6346_03 : ~halts (TM_from_str "1RB1RF_0RC1LG_0RD1RA_1LE1LB_1LC0LE_1RC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_0LD1LA_1RE1RB_1RC0RE_1LC0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6346_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_1LE1LG_1RF1LB_---0RD_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_1RE1RG_1LF1RB_---0LD_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
