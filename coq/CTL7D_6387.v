(* CTL7D_6387.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6387) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6387_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD1RA_1LE0LF_1LG1LF_---1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD1LA_1RE0RF_1RG1RF_---1RC_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6387_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_0RD0LE_1LD0RC_1LE1LA_0RG1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0LD0RE_1RD0LC_1RE1RA_0LG1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
