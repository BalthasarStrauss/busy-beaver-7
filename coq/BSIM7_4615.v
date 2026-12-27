(* BSIM7_4615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12510675007394 ops=33182274 p=12 *)
Lemma bsim_4615_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0LB1LC_1LF0LD_1LG---_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33182290). vm_cast_no_check (eq_refl (Some true)). Qed.
