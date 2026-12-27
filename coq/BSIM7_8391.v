(* BSIM7_8391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129246203394698 ops=39445128 p=12 *)
Lemma bsim_8391_00 : halts (TM_from_str "1RB1LD_1RC0LB_1LD1RE_1LD1LB_---0RF_1RG0RB_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39445144). vm_cast_no_check (eq_refl (Some true)). Qed.
