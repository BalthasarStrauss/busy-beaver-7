(* FAR7X_005.v — 8 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 5) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_00 : ~halts (TM_from_str "1RB0RC_0LC---_1LD0LD_0RE1LC_1RC1LF_1RG0RE_1RA0RF") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RG_1RE---_0RF1LG_1RG1LA_1LE0LE") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_02 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD---_0RE1LF_1RF1LG_1LD0LD_1RA0RE") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_03 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD---_1LE0LE_1RF1LD_1RD1LG_1RA0RF") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD---_1LE0LE_0RF1LD_1RD1LG_1RA0RF") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_05 : ~halts (TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RE0RA_1RF0RD_0RG0RB_1RC---") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X CPS_LRU_QSym_FAR mir=False *)
Lemma far7x_005_06 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_1RF0RD_0RG0LE_0LB---") c0.
Proof. apply (prove_far7x_orig _ (CPS_LRU_QSym_FAR 20000 10000 1 2 0 2 4 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RWL_mod_QSym_FAR mir=False *)
Lemma far7x_005_07 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1LG_1LE0LE_1RF1LD_1RA0LB_---0LC") c0.
Proof. apply (prove_far7x_orig _ (RWL_mod_QSym_FAR 20000 10000 0 2 0 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.
