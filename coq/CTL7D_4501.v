(* CTL7D_4501.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4501) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4501_00 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB1RG_0LA0LE_1RF0LB_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB1LG_0RA0RE_1LF0RB_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4501_01 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_0LC0LG_1RA1LA_1RD0RC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE1RD_0RC0RG_1LA1RA_1LD0LC_0LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4501_02 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RG_0LE1LD_1LF1LA_0RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0LG_0RE1RD_1RF1RA_0LA0RD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4501_03 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RG_0LE1LD_1RF1LA_0RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0LG_0RE1RD_1LF1RA_0LA0RD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4501_04 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RC0RD_1RE---_1LB1RC_0LA0LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_0LC0LD_1LE---_1RB1LC_0RA0RF_1LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4501_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LD_1LF1LA_1RE0RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0RD_1RF1RA_1LE0LG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
