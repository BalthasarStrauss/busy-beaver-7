(* CTL7D_2486.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2486) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RF1LD_0LE0RA_0RB0LD_1RG0RC_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF1RD_0RE0LA_0LB0RD_1LG0LC_0RF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_01 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_0RF0LG_1LA1RE_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_0LF0RG_1RA1LE_1RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_02 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2486_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD0LB_0RE0RC_1RA0RA_1LC0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LD0RB_0LE0LC_1LA0LA_1RC0RD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2486_04 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LA_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0RA0LF_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0LA0RF_0RB0RF_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA0LD_1LA1RF_1LF0RD_0RC1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA0RD_1RA1LF_1RF0LD_0LC1RB_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RA_1LE1LF_0LB0LE_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LA_1RE1RF_0RB0RE_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_0LE1LE_1RF1LD_0RB0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_0RE1RE_1LF1RD_0LB0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD---_1LE0LE_1RF0LD_1LG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD---_1RE0RE_1LF0RD_1RG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_1RC0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_1LC0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_12 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD---_0LE1LD_1RF0LA_0RA1RF_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD---_0RE1RD_1LF0RA_0LA1LF_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2486_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LF_0RA0LE_0LF1RC_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RF_0LA0RE_0RF1LC_1LA0RC_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RA_1RA0LE_0LD0LF_0LD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LA_1LA0RE_0RD0RF_0RD0LA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2486_15 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
