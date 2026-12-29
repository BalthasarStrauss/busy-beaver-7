(* CTL7D_274.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 274) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_02 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_03 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_04 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_06 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_12 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_15 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_16 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_17 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_18 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_19 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_20 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_21 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_1RG1RD_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_1LG1LD_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_22 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_274_24 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_0LA0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LC_1LE1RD_1RF0LC_0RA0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
