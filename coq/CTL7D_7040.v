(* CTL7D_7040.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7040) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_00 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LC0RD_---0RE_0RF0LG_1LF1LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RC0LD_---0LE_0LF0RG_1RF1RA_1RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_01 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RF1RG_---1LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LF1LG_---1RB_0RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7040_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_1LC1RF_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_1RC1LF_0LG1LD_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7040_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE1LE_0LC0RE_1LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE1RE_0RC0LE_1RA1RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_04 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1RD1LB_0LB1LA_0RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LF_1LD1RB_0RB1RA_0LF1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD---_0RA1RE_1RF0LF_0RA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD---_0LA1LE_1LF0RF_0LA1RG_0RF1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_06 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_0RF0LE_0RG---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_0LF0RE_0LG---_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RF0LD_1LE1LC_0RA1RC_0LD1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LF0RD_1RE1RC_0LA1LC_0RD1LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LE0LD_0RC0LC_1LF1RF_0RA0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RE0RD_0LC0RC_1RF1LF_0LA0RA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_09 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_0RA1LE_0LD1LE_0RA1RG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD---_0LA1RE_0RD1RE_0LA1LG_1LD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0LG_1LE0RC_1RA0LD_1RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1LD0RG_1RE0LC_1LA0RD_1LG---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_11 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LE_1RA0LC_1LD0RA_1RA---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RE_1LA0RC_1RD0LA_1LA---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_12 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RF1LD_1RD0RE_0RB1LB_1LC---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LF1RD_1LD0LE_0LB1RB_1RC---_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD0LB_1RF1LE_0RB0LC_1LC0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD0RB_1LF1RE_0LB0RC_1RC0LC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RE0LD_1LB0LB_1RF1RE_0RA0RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LE0RD_1RB0RB_1LF1LE_0LA0LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7040_15 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0RC_1RE1RG_1LB1LE_---1LA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0LC_1LE1LG_1RB1RE_---1RA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
