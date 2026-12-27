(* CTL7D_4599.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4599) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4599_00 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RB_0LA1LD_---0RC_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LB_0RA1RD_---0LC_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4599_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1LB_0RF1LA_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE1RB_0LF1RA_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4599_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RC_1LF1LE_1RG1RC_0LD1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LC_1RF1RE_1LG1LC_0RD1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
