(* CTL7D_6419.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6419_00 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LD_1LD1LB_1LG1RA_0RC0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RD_1RD1RB_1RG1LA_0LC0LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6419_01 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RE_0LD1RC_0LA1RF_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD1LE_0RD1LC_0RA1LF_1RG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
