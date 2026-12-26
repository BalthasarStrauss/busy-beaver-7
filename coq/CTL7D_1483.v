(* CTL7D_1483.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_00 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RF0LD_1LE1LF_1RA1RA_1RE0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LF0RD_1RE1RF_1LA1LA_1LE0RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_01 : ~halts (TM_from_str "1RB1RC_1LC1LA_1LD0RA_0LB1LE_1LF0LC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RA_1RD0LA_0RB1RE_1RF0RC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_02 : ~halts (TM_from_str "1RB1RC_1LC1LB_0RD0LC_1RE1LG_1RA0RF_1RD0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_0LD0RC_1LE1RG_1LA0LF_1LD0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_03 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RD1RA_1LE0RF_0LB0LE_0RG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1LD1LA_1RE0LF_0RB0RE_0LG1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_04 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RF1RD_1RG0LE_0LB1LE_0RA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1LF1LD_1LG0RE_0RB1RE_0LA0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_05 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0LB_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0RB_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_06 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0LB_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0RB_1LA1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_07 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0LG_1RA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0RG_1LA0LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_08 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0RB_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0LB_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_09 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0RB_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0LB_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_10 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0RB_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0LB_1LA1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_11 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA1LG_1RA0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA1RG_1LA0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_12 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF0RB_1LE---_1RA0LG_0RE1RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1LF0LB_1RE---_1LA0RG_0LE1LC_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_13 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RB1RD_0RF1LB_1LD0LB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LB1LD_0LF1RB_1RD0RB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_14 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF---_0RC0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF---_0LC0RG_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_15 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF---_0RC0LG_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF---_0LC0RG_1RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_16 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF0RG_0RC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF0LG_0LC0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_17 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF0RG_0RC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF0LG_0LC0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_18 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LG0RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_19 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RA1RC_1LF1RG_0RC0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD0RB_1LA1LC_1RF1LG_0LC0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_20 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0LA1RD_0LB0LF_1LG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0RA1LD_0RB0RF_1RG0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_21 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0LA1RD_0LB0LF_1LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0RA1LD_0RB0RF_1RG0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_22 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_---0LB_1RA1RF_0LA0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_---0RB_1LA1LF_0RA0LG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_23 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_---0LB_1RA1RF_0RE0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_---0RB_1LA1LF_0LE0LG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1483_24 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_1LD0LB_1RA1RF_0RG0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_1RD0RB_1LA1LF_0LG0LD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
