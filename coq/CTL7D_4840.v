(* CTL7D_4840.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4840) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_00 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RB_1RG0LE_1LF0RE_0LD0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0LB_1LG0RE_1RF0LE_0RD0RC_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1RE0LE_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1LE0RE_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RB_1LB0RA_0LA0LF_0LD1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LB_1RB0LA_0RA0RF_0RD1RE_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_1RF0LC_0LD0RG_0LD1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RE_1LF0RC_0RD0LG_0RD1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_04 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1RE_1LE0RF_1LB0LD_1RC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1LE_1RE0LF_1RB0RD_1LC0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4840_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RF0LC_0LD0RA_1RA1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_0LF0RC_0RD0LA_1LA1LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
