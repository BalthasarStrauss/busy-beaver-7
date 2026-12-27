(* BSIM7_4952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89324826085144 ops=31143063 p=12 *)
Lemma bsim_4952_00 : halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LE0LF_0RD0RG_1LA---_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31143079). vm_cast_no_check (eq_refl (Some true)). Qed.
