(* CTL7D_6642.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6642) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6642_00 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LF0LD_1LE0RA_0LB1LG_1RD1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RF0RD_1RE0LA_0RB1RG_1LD1LD_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6642_01 : ~halts (TM_from_str "1RB1RD_0LC---_0LF1LD_1RA0LE_1RG1LF_0LG1LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0RF1RD_1LA0RE_1LG1RF_0RG1RC_0LA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6642_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_1RE0LE_0LC1RF_0RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RB_1LE0RE_0RC1LF_0LA0LG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6642_03 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RE0LD_1LC1LD_---0LA_0RG0LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_1LE0RD_1RC1RD_---0RA_0LG0RE_1LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6642_04 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0RG_0LD0LE_1LF0RC_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD0LG_0RD0RE_1RF0LC_0LA1LE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6642_05 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RE_0LD0LE_1LF0RC_0RA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LE_0RD0RE_1RF0LC_0LA1LE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6642_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LA0RB_1LE0RF_1LA0LC_1RA---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RA0LB_1RE0LF_1RA0RC_1LA---_0LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
