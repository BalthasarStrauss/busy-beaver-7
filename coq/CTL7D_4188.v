(* CTL7D_4188.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4188) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_00 : ~halts (TM_from_str "1RB1RG_1LC---_0RG0LD_1RE0LC_0RF1LD_1RA0RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LG0RD_1LE0RC_0LF1RD_1LA0LE_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_01 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RF0LD_1LE0RD_0LC0LE_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LF0RD_1RE0LD_0RC0RE_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD0LB_1RA0RC_1LB0RF_1RF0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LD0RB_1LA0LC_1RB0LF_1LF0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_03 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RE0LC_1LF---_0LA0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LE0RC_1RF---_0RA0RC_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0LE0RA_0LF1RA_1RF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD0RC_0RE0LA_0RF1LA_1LF1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1LA_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1RA_0LD1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_---1LD_1LE1RA_0LF0LE_1LG0LG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_---1RD_1RE1LA_0RF0RE_1RG0RG_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_07 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA1RE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA1LE_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4188_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LD1LB_0LE---_1LF0RF_1RA1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RD1RB_0RE---_1RF0LF_1LA1LF_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LD_1LF0RB_1RB---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RD_1RF0LB_1LB---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_10 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD0LC_0LE1LA_1RF1RA_1RE0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RD0RC_0RE1RA_1LF1LA_1LE0LB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_12 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_1RG1LE_1RA0LF_0LG0RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_1LG1RE_1LA0RF_0RG0LB_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0RA_1RE0LC_1LF0RF_1LB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1LD0LA_1LE0RC_1RF0LF_1RB0RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_1RC0LF_1LE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_1LC0RF_1RE0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4188_15 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LC1LD_1LE1LA_0LF1RD_0LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RC1RD_1RE1RA_0RF1LD_0RD0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4188_16 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RD_0RA0LE_1RD0LF_0LG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LD_0LA0RE_1LD0RF_0RG---_0LE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
