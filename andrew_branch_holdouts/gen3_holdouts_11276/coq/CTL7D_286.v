(* CTL7D_286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_06 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LB0RC_1RG0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RB0LC_1LG0RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_15 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_16 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_17 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_18 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_19 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_20 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_21 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_22 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_23 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_286_24 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
