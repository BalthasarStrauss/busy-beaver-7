(* RRBA7_278.v — 1 machine-checked BB(7) RRBA proofs (shard 278) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_278_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0LE0RB_---1RF_1RA0RG_0RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.
