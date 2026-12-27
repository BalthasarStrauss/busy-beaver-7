(* CTL7D_4409.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4409) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_00 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LG_0LA1LC_0LF---_0RA1RC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RG_0RA1RC_0RF---_0LA1LC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4409_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RD1LB_0RG0RF_1LC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RB_1LD1RB_0LG0LF_1RC1LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RB1LD_1LE0LC_1LA0RG_1RA1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LB1RD_1RE0RC_1RA0LG_1LA1LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_03 : ~halts (TM_from_str "1RB1RF_1LC0LD_---0LD_1RA1RE_0RF1LB_1RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---0RD_1LA1LE_0LF1RB_1LA0RG_1RF0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LF_0RB0LD_1RG1RB_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE0RF_0LB0RD_1LG1LB_1RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4409_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1LB_0RC0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE1RB_---1RB_0LC0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4409_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1LB_0RC0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE1RB_---1RB_0LC0LG_0LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_07 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0LF_0LD1LE_1LF0LE_1LA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0RF_0RD1RE_1RF0RE_1RA---_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_08 : ~halts (TM_from_str "1RB1RG_1LC---_1LG0RD_1RC1LE_0LF0LG_1LD0LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RG0LD_1LC1RE_0RF0RG_1RD0RE_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4409_09 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RG_1LF0RE_---1LC_0RC0LB_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LG_1RF0LE_---1RC_0LC0RB_0RE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LG_1LD1LE_1LF0LF_1RA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RG_1RD1RE_1RF0RF_1LA0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4409_11 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD0RA_1RB1LD_---0LF_1LG0LA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_0RD0LA_1LB1RD_---0RF_1RG0RA_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
