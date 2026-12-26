(* CTL7D_1586.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1586) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_00 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RD1LD_1RA0LD_1RF1RE_1RC1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LD1RD_1LA0RD_1LF1LE_1LC1RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_01 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RE1LD_1LB0LD_1RF0RF_1RA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LE1RD_1RB0RD_1LF0LF_1LA1RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_02 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1LC_0RA1LB_0RF1RE_0LD1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1RC_0LA1RB_0LF1LE_0RD1LD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_03 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1LC_1RD0RA_1RF0LC_1RA1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1RC_1LD0LA_1LF0RC_1LA1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_04 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1LC_1RE0LA_1RA0LF_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1RC_1LE0RA_1LA0RF_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_05 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1RE0LC_1LC1RF_0LA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1LE0RC_1RC1LF_0RA0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_06 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1RE0LC_1LC1RF_0LA0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1LE0RC_1RC1LF_0RA0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_07 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1RE0LC_1LC1RF_1LC0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1LE0RC_1RC1LF_1RC0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1RE0LC_0LE1RF_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1LE0RC_0RE1LF_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_09 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1RE0LC_1LC1RF_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1LE0RC_1RC1LF_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_10 : ~halts (TM_from_str "1RB1RE_0LC1LB_0RD0LB_1RA1LD_1RF0RG_0LG---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_0LD0RB_1LA1RD_1LF0LG_0RG---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_0RD0LB_1RA1LG_1RD0RF_1LB1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_0LD0RB_1LA1RG_1LD0LF_1RB1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD0LB_0RA0LF_0RF1RD_1RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD0RB_0LA0RF_0LF1LD_1LG1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD1LA_0RA0RD_1RF0LB_0RG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD1RA_0LA0LD_1LF0RB_0LG0LD_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD1LC_0RA0LB_0RD1RF_0RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD1RC_0LA0RB_0LD1LF_0LG1LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_15 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LD1LC_0RA0LB_0RD1RF_1RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RD1RC_0LA0RB_0LD1LF_1LG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_16 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1LB1LF_1RA1LG_---0RB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1RB1RF_1LA1RG_---0LB_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_17 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1RE1LF_1RA1LG_---0RB_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1LE1RF_1LA1RG_---0LB_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_18 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE1LD_0LC0LD_1RF1RA_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE1RD_0RC0RD_1LF1LA_1LG0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_19 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LF1LD_1RA1LD_0LB0RC_1RG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RF1RD_1LA1RD_0RB0LC_1LG0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_20 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE0LD_0LE0LG_1LA1RF_1LC1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE0RD_0RE0RG_1RA1LF_1RC1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_21 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE0LD_0RE0LG_1LA1RF_1LC1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE0RD_0LE0RG_1RA1LF_1RC1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_22 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE0LD_1LE0LG_1LA1RF_1LC1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE0RD_1RE0RG_1RA1LF_1RC1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_23 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LC_1RE0LE_1RF0LG_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_0RD1RC_1LE0RE_1LF0RG_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1586_24 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RD0LB_1LE1RD_0LF0LG_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_0LD0RB_1RE1LD_0RF0RG_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
