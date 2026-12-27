(* BSIM7_9940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84870125407631 ops=43461102 p=8 *)
Lemma bsim_9940_00 : halts (TM_from_str "1RB1LD_1LC0RE_1RA1LC_1LF0LC_0RF0RD_1RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43461118). vm_cast_no_check (eq_refl (Some true)). Qed.
