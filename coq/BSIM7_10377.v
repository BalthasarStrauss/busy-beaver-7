(* BSIM7_10377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123013138210172 ops=44233533 p=12 *)
Lemma bsim_10377_00 : halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1RE0RG_1LB0RF_0LB0LD_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44233549). vm_cast_no_check (eq_refl (Some true)). Qed.
