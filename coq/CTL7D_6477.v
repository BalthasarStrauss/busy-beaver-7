(* CTL7D_6477.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6477) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_00 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0RD_1RE0LF_1LB0RA_0LG0RD_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_---0LD_1LE0RF_1RB0LA_0RG0LD_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LG0LD_0RA1LF_1RF0LC_1LD0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RG0RD_0LA1RF_1LF0RC_1RD0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6477_02 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LC1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_03 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0RB_0LE---_1LF1LA_0LG0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0LB_0RE---_1RF1RA_0RG0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_04 : ~halts (TM_from_str "1RB1RD_0RC1RA_0LD1RF_1LE---_0LF0LE_0RG0RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0RD1LF_1RE---_0RF0RE_0LG0LA_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_05 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_0LF0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_0RF0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_06 : ~halts (TM_from_str "1RB1RE_0RC---_0RD1RD_1LE0LG_0LF1RA_0LE1LD_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD1LD_1RE0RG_0RF1LA_0RE1RD_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0RB_1LE1RB_0RB0LF_1LG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA0LB_1RE1LB_0LB0RF_1RG0RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_08 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RE_1LG1RA_1LF0RC_0LD1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LE_1RG1LA_1RF0LC_0RD1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_09 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0LD_1LD1LB_0RF0LC_0RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD0RD_1RD1RB_0LF0RC_0LG---_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6477_10 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LG1RD_0LB0RB_0RF---_1LC0RE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0RG1LD_0RB0LB_0LF---_1RC0LE_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
