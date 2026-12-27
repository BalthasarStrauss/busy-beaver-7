(* CTL7D_5556.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5556) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5556_00 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1LE_0LE0RF_1LC0LE_1RE1RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD1RE_0RE0LF_1RC0RE_1LE1LA_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5556_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD---_1LE0RG_0RG0LF_1RC0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD---_1RE0LG_0LG0RF_1LC0RD_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5556_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1RF_---0LE_0RG0LF_1RA1LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1LF_---0RE_0LG0RF_1LA1RE_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
