(* BSIM7_9864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87043435005 ops=43182858 p=12 *)
Lemma bsim_9864_00 : halts (TM_from_str "1RB0RE_1LC1RE_1RD0LC_0LE0RF_1RA1LC_0RG---_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43182874). vm_cast_no_check (eq_refl (Some true)). Qed.
