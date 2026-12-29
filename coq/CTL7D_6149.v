(* CTL7D_6149.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6149) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_00 : ~halts (TM_from_str "1RB1RD_0LC1LE_1RA1LD_1LB1RF_1LG0RA_0RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RE_1LA1RD_1RB1LF_1RG0LA_0LA0LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_---1RE_0RG1LF_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_---1LE_0LG1RF_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_02 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LB1LD_1LF1RA_0RC0RE_1LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RB1RD_1RF1LA_0LC0LE_1RD1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LF_0LB0LC_0RF1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RF_0RB0RC_0LF1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_04 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD---_0LD1RA_1LE1LD_1LG0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD---_0RD1LA_1RE1RD_1RG0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1LF1RD_1RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1RF1LD_1LA1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6149_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LC_---1LE_0LF1LF_0RG0LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RC_---1RE_0RF1RF_0LG0RE_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
