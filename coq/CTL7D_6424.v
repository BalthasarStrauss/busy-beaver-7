(* CTL7D_6424.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6424) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6424_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_1RE1LF_0RA0RD_0LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_1LE1RF_0LA0LD_0RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6424_01 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0RC_1RE0LE_1LE1LF_1RD1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD0LC_1LE0RE_1RE1RF_1LD1LA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6424_02 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0LC_0RG0RE_1LE1LF_1RD1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD0RC_0LG0LE_1RE1RF_1LD1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
