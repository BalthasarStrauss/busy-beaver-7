(* CTL7D_7005.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7005) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_00 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RB_1RE1RG_1LA1LE_1RB0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD0LB_1LE1LG_1RA1RE_1LB0RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_01 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RE---_0RA1RF_0RB1RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LE---_0LA1LF_0LB1LG_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_02 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LA0LD_0LE1LB_0RF0LB_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RA0RD_0RE1RB_0LF0RB_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_03 : ~halts (TM_from_str "1RB1RF_0RC1LA_0LD0RD_1LE0LG_0RA1LC_1RB0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_0RD0LD_1RE0RG_0LA1RC_1LB0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7005_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LB_0LF1LG_1LA1RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE0RB_0RF1RG_1RA1LB_1RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7005_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0LD_1RE0LF_1LA0LG_1LE0LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---0RD_1LE0RF_1RA0RG_1RE0RB_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_06 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RA_1LE0LE_0LF0LD_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LA_1RE0RE_0RF0RD_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7005_07 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RF0LD_1LE1LE_1LB---_0LA0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LF0RD_1RE1RE_1RB---_0RA0LA_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
