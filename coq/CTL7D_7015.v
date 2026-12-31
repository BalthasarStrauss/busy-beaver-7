(* CTL7D_7015.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7015) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7015_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA1LD_1LE0LA_1RF0LB_---0RB_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA1RD_1RE0RA_1LF0RB_---0LB_0LE1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7015_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE0LD_0LC1LA_1RE0RF_1LG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RE0RD_0RC1RA_1LE0LF_1RG---_0LA1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7015_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_1RE0LB_1RF0RA_0LE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_1LE0RB_1LF0LA_0RE0LD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7015_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RE_0LE---_0LC1LB_1LG1LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0LE_0RE---_0RC1RB_1RG1RF_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7015_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LF_0LE0RE_1LB0LG_0LA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0LD1RF_0RE0LE_1RB0RG_0RA0LF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7015_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RE_1LE1LB_1RA1RF_1LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB1LE_1RE1RB_1LA1LF_1RA0RB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
