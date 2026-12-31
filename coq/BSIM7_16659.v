(* BSIM7_16659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776688171309 ops=22730721 p=10 *)
Lemma bsim_16659_00 : halts (TM_from_str "1RB1LD_0RC0LD_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730737). vm_cast_no_check (eq_refl (Some true)). Qed.
