(* CTL7D_6964.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6964) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6964_00 : ~halts (TM_from_str "1RB1RG_0RC0RE_0LD1RE_1LB0LC_0RA1RF_1LG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_0RD1LE_1RB0RC_0LA1LF_1RG---_1RD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6964_01 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD0RA_1RE0LF_1RF0RB_1LD1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_0RD0LA_1LE0RF_1LF0LB_1RD1LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6964_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RA0RE_1RF0LF_1RC---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LA0LE_1LF0RF_1LC---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6964_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RG_0RE0RG_1LF---_0LB1LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LG_0LE0LG_1RF---_0RB1RF_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
