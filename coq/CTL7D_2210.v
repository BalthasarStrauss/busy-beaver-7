(* CTL7D_2210.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_00 : ~halts (TM_from_str "1RB1RG_1RC1RG_0RD0LF_1RE0LE_1LF0LD_0RA1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_0LD0RF_1LE0RE_1RF0RD_0LA1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_01 : ~halts (TM_from_str "1RB1RG_1RC1RG_0RD1LC_1RE0LE_1LF---_1RB0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_0LD1RC_1LE0RE_1RF---_1LB0RA_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_02 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1LC_---1LE_0LF0LE_1LA1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1RC_---1RE_0RF0RE_1RA1LA_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_03 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1LG_0RE0LD_1LF1RA_0LC---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1RG_0LE0RD_1RF1LA_0RC---_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_04 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1RA_1RC0LE_1LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1LA_1LC0RE_1RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_05 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD1RA_1RC0LE_1LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD1LA_1LC0RE_1RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2210_06 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD---_0LE0RA_1RF0LF_1LD0LA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD---_0RE0LA_1LF0RF_1RD0RA_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
