(* CTL7D_016.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 16) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LE_1RF0LC_1LC0LD_1RA0RD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RE_1LF0RC_1RC0RD_1LA0LD_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RA_1LE0LD_0LF1LE_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LA_1RE0RD_0RF1RE_1LA0RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD0LB_1RE0LG_0RF0LB_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD0RB_1LE0RG_0LF0RB_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
