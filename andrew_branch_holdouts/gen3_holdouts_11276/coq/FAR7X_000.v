(* FAR7X_000.v — 9 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 0) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE0RG_0RC---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RD_0LD0LF_0LE0LG_0LC---") (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RF---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LF_0RA0LD_1RD1RA_1LC1LG_0LF---") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RD_0LD0LF_0LE1LG_1LE---") (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE0LG_1RA---") (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_000_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_1RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1LG_1LE---") (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_1LB---") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_0LA---") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RE---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_0LE---") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.

(* FAR7X NG_QSym_FAR mir=True *)
Lemma far7x_000_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0LC_1LE0RF_0LB0LF_1RC1RD_0LA---") (NG_QSym_FAR 20000 10000 3 1 0 0 true)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
