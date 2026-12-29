(* CTL7D_6651.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6651) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6651_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RE0LD_0LC1RE_1LB0RA_1RE0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LE0RD_0RC1LE_1RB0LA_1LE0LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6651_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RC_1RF0LD_1RB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LC_1LF0RD_1LB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6651_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE0LB_1LF1LD_1RA0LA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE0RB_1RF1RD_1LA0RA_0RB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
