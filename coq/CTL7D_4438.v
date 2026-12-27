(* CTL7D_4438.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4438) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0RD_1RG0RE_1LF0RB_0LB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0LD_1LG0LE_1RF0LB_0RB0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_01 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1RE_1LE1LC_0RF0LA_0LG0RB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0RD1LE_1RE1RC_0LF0RA_0RG0LB_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4438_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0RD_1LB1LE_1LA1LG_1RB1LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0LD_1RB1RE_1RA1RG_1LB1RG_0RE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_03 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_04 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RF_0LE0LB_1LA0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1LF_0RE0RB_1RA0LC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_05 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RF_1LD0LE_1LA1LF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1LF_1RD0RE_1RA1RF_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_06 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LC_1LE0RA_1RF1LG_---0RD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD1RC_1RE0LA_1LF1RG_---0LD_1RC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_07 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_1LE1LB_1RB0RB_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_1RE1RB_1LB0LB_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1RE0LG_0RF---_0RB1LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1LE0RG_0LF---_0LB1RG_1LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4438_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LD_1LF1LA_1RG0RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0RD_1RF1RA_1LG0LG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
