(* BSIM7_3850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=268622410106927 ops=29918745 p=12 *)
Lemma bsim_3850_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1LE0RA_1LA1LD_0LD---_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29918761). vm_cast_no_check (eq_refl (Some true)). Qed.
