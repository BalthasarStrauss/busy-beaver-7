(* CTL7D_6448.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6448) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6448_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LB_0RE1RA_1RC0LG_---1LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RB_0LE1LA_1LC0RG_---1RG_0RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6448_01 : ~halts (TM_from_str "1RB1RE_0RC0RC_1LC1LD_0RA0LG_---1RF_0RG1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LC_1RC1RD_0LA0RG_---1LF_0LG1LA_1RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6448_02 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0LF_1LD1LA_0RB0RE_1LG1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0RF_1RD1RA_0LB0LE_1RG1LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6448_03 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LD_1LD1LB_1RF0LC_1LG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0RD_1RD1RB_1LF0RC_1RG---_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6448_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE0RD_0LE1RA_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1LD---_1RE0LD_0RE1LA_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6448_05 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1LD_1LE0LD_1RE1LF_1LC0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_---1RD_1RE0RD_1LE1RF_1RC0LA_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6448_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RF0LD_0RD1LE_1RB0LC_0RB1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LF0RD_0LD1RE_1LB0RC_0LB1LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
