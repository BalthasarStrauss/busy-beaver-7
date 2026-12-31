(* CTL7D_7010.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7010_00 : ~halts (TM_from_str "1RB1RF_0RC1RG_0RD---_1LE1RC_0LF0LE_0RA0RG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_0LD---_1RE1LC_0RF0RE_0LA0LG_1RE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7010_01 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD1LB_0LE---_1RA0RE_1LG0RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD1RB_0RE---_1LA0LE_1RG0LE_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7010_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE1RF_---1LF_0RA1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_0LE1LF_---1RF_0LA1LG_1RC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7010_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE1RF_---1RF_0RA1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_0LE1LF_---1LF_0LA1LG_1RC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7010_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LB_0RE0LG_0RA1RA_1RD0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RB_0LE0RG_0LA1LA_1LD0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7010_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_1LA0LE_1RG0LC_0RF1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RD_1RA0RE_1LG0RC_0LF1LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7010_06 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1LE_0LE0LD_1LB0LA_0RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1RE_0RE0RD_1RB0RA_0LG---_1LA1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7010_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1RE0LE_1RF0LD_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1LE0RE_1LF0RD_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
