(* BSIM7_5426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279439676103 ops=30293328 p=12 *)
Lemma bsim_5426_00 : halts (TM_from_str "1RB1LF_1RC0RA_1RD---_1LE1RG_1RB1RA_1LE0LF_0RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293344). vm_cast_no_check (eq_refl (Some true)). Qed.
