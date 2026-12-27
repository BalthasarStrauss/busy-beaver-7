(* CTL7D_3461.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3461) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LA_1LE0LD_1LB0LF_0LF1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RA_1RE0RD_1RB0RF_0RF1RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1LD_1LE0RF_1RB0LF_1LE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1RD_1RE0LF_1LB0RF_1RE0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_02 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RE_1LE0RF_0LE0LF_1RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD1LE_1RE0LF_0RE0RF_1LA0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LF_1RA0LE_1LB1LE_1RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1RF_1LA0RE_1RB1RE_1LB1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3461_04 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LB1LE_1RF0LD_0RA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RB1RE_1LF0RD_0LA1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_05 : ~halts (TM_from_str "1RB1RG_1RC1LA_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3461_06 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RA_0LE1LA_0LA0LB_---1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0LA_0RE1RA_0RA0RB_---1RD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
