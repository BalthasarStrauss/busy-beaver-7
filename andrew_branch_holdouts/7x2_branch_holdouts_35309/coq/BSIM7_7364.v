(* BSIM7_7364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4243427621976473 ops=283995946 p=12 *)
Lemma bsim_7364_00 : halts (TM_from_str "1RB1LC_1RC---_1RD1RE_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 283995962). vm_cast_no_check (eq_refl (Some true)). Qed.
