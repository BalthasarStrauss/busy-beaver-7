(* CTL7D_5960.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5960) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_00 : ~halts (TM_from_str "1RB1RE_1LC0LD_0LB1LA_1LG0RE_1RF---_1LB0RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0RB1RA_1RG0LE_1LF---_1RB0LF_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_0LB1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_0RB1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_1LC1RF_---1RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_1RC1LF_---1LB_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LF0LD_1RA0RD_0RB0LF_1LG---_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RF0RD_1LA0LD_0LB0RF_1RG---_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA1LD_0RA0LC_1RG1RF_1LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA1RD_0LA0RC_1LG1LF_1RC1LA_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_0LG1RA_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_0RG1LA_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5960_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RE0LD_1LC1LD_1RA0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LE0RD_1RC1RD_1LA0LF_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_07 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RE_0LF1LC_1LD0RC_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB1LE_0RF1RC_1RD0LC_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_1LE---_0LC0LE_0RG1RD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_1RE---_0RC0RE_0LG1LD_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RF1LD_0LE0LD_0RB1RA_---0RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LF1RD_0RE0RD_0LB1LA_---0LA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_10 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RG_0RF0LE_0LA0LC_0LD0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LG_0LF0RE_0RA0RC_0RD0LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_11 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RF1LD_1LE0LB_1LC0RA_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0LF1RD_1RE0RB_1RC0LA_0LA1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_12 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RG1LD_1RE1LB_1RA1LF_0RD1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LG1RD_1LE1RB_1LA1RF_0LD1LF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_13 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5960_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
