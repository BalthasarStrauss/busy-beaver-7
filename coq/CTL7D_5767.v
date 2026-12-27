(* CTL7D_5767.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5767) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_00 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RF_0LA0LE_1LG0RC_0LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LF_0RA0RE_1RG0LC_0RG0LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_01 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RF0LD_1RD1LE_0LA0LF_0RA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LF0RD_1LD1RE_0RA0RF_0LA0RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_0RA1LD_1RA1RF_1RB0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RC_0LA1RD_1LA1LF_1LB0LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1LC_1RE0LE_0RF0LB_0RA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1RC_1LE0RE_0LF0RB_0LA0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5767_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5767_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD---_0LG1LE_0RF1LF_0LG0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD---_0RG1RE_0LF1RF_0RG0LE_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
