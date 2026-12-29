(* CTL7D_179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LG0RD_1RE1LD_1RA0RF_0LE1RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_17 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_19 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_20 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_21 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_179_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE1RD_1LA0LF_0RE1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RG0RD_1RE1LD_1RA0RF_0LE1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
