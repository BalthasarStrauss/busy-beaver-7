(* CTL7D_6223.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6223) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6223_00 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RA_0LE0LD_1LF---_0RB0LG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1LA_0RE0RD_1RF---_0LB0RG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6223_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1RC_0LE1RE_1LD0LA_1RG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RD1LC_0RE1LE_1RD0RA_1LG---_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6223_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LE1LD_1LB0LD_0RF---_1RA0RC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0RE1RD_1RB0RD_0LF---_1LA0LC_1LF0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6223_03 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1RF1RA_---1LE_1RC0LE_1RB1LA_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6223_04 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1LA1LE_---1LF_1LC0LF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LG_1RA1RE_---1RF_1RC0RF_0RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
