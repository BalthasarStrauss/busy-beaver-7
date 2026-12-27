(* CTL7D_6024.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6024) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RE1LE_0RA0LF_1RB0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LE1RE_0LA0RF_1LB0RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_01 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_1LG0LE_0RE1LB_1RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_1RG0RE_0LE1RB_1LC0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_02 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LC1LD_0LE0RC_0RA1LE_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RC1RD_0RE0LC_0LA1RE_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_03 : ~halts (TM_from_str "1RB1RG_0LC0LA_1LG1LD_1LE0LB_0RF0RE_1LB1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_1RG1RD_1RE0RB_0LF0LE_1RB1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_04 : ~halts (TM_from_str "1RB1RG_0LC0LE_0RD0RB_1RE0RA_1LF1LC_0RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0LD0LB_1LE0LA_1RF1RC_0LG1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6024_05 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LE0LD_1LB1LF_1RF0LB_1LA---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0RE0RD_1RB1RF_1LF0RB_1RA---_0LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RC_1LE0LF_1LF0LD_0RA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LC_1RE0RF_1RF0RD_0LA0LC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_07 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RD1LD_1LF0RE_0LA1RD_0RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1LD1RD_1RF0LE_0RA1LD_0LG0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_08 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_1LB1LC_0RG1LF_---0RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_1RB1RC_0LG1RF_---0LA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LE---_1LF1LG_1LA0LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_1RE---_1RF1RG_1RA0RG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_1LE0LG_0LC0LE_0RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_1RE0RG_0RC0RE_0LF0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_---0LD_1RE1LD_0LF0RG_0RA1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_---0RD_1LE1RD_0RF0LG_0LA1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_0RF1RA_1LE0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_0LF1LA_1RE0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_0RA1LD_1RA1RF_1LA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RC_0LA1RD_1LA1LF_1RA0LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_0RE1LF_0RB0RA_0LE0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_0LE1RF_0LB0LA_0RE0RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_15 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0LF_1LE1LC_0RB0LD_0LC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0RF_1RE1RC_0LB0RD_0RC0LE_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6024_16 : ~halts (TM_from_str "1RB1RG_1RC1RG_0LD0RA_---1LE_1LF0LE_1RF0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_0RD0LA_---1RE_1RF0RE_1LF0RC_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
