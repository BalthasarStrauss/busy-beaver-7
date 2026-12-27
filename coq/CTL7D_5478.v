(* CTL7D_5478.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5478) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_00 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1LA_0LC0LA_0RF---_0RG0LD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1RA_0RC0RA_0LF---_0LG0RD_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5478_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD1RG_1LE1RE_1LA0LE_1RG---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0RD1LG_1RE1LE_1RA0RE_1LG---_0LB1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0RB_0LE1LD_0RB1LF_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0LB_0RE1RD_0LB1RF_1LA0RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_03 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LC1RD_1RA0LE_---1LF_0RB1LD_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1RC1LD_1LA0RE_---1RF_0LB1RD_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_04 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_0RE0LA_1LD1RF_0RA1RE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_0LE0RA_1RD1LF_0LA1LE_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_1LE0LG_0LC0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_1RE0RG_0RC0RE_0LG1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0RB_0RE0LF_0RF---_1RA0LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0LB_0LE0RF_0LF---_1LA0RC_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5478_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_0LG1LE_0RB1LF_1RC1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LA_0RG1RE_0LB1RF_1LC1RC_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5478_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0RF0LE_0LD1LD_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_0LF0RE_0RD1RD_1LA0LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
