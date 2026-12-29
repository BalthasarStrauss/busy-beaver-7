(* CTL7D_6557.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_00 : ~halts (TM_from_str "1RB1RE_0LC0LG_---1RD_1LA0LD_0RG1LF_1RA0RB_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_---1LD_1RA0RD_0LG1RF_1LA0LB_1RD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LA0LD_1LE---_1LC1LF_1RB0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RA0RD_1RE---_1RC1RF_1LB0LG_0LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_02 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LC1LD_0LE1LD_0LF0RF_1RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RC1RD_0RE1RD_0RF0LF_1LA0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6557_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LD_1LE0RG_1LA0LC_1RD1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RD_1RE0LG_1RA0RC_1LD1LB_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RA---_1RF1LG_1RB1LC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RC_0LA---_1LF1RG_1LB1RC_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RF0RC_1LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LF0LC_1RB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6557_06 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1LC_0RE0LC_1RF1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1RC_0LE0RC_1LF1LE_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_07 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD0LB_1LC1LE_0RG0RA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LD0RB_1RC1RE_0LG0LA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6557_08 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0LC_0RE0RA_1RF0LF_1LE1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD0RC_0LE0LA_1LF0RF_1RE1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6557_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1RD_1LE0LC_---1LC_1RA0LD_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF1LD_1RE0RC_---1RC_1LA0RD_0LB1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6557_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_1RE0RC_1RF1RD_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RD0RB_1LE0LC_1LF1LD_1LA0LA_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
