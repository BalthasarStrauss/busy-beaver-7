(* BSIM7_14579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51028410263 ops=21107182 p=12 *)
Lemma bsim_14579_00 : halts (TM_from_str "1RB0RE_1LC0RD_0RE1LD_1LC0LF_1RA1RD_1LG1LE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21107198). vm_cast_no_check (eq_refl (Some true)). Qed.
