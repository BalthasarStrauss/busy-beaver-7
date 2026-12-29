(* BSIM7_15132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72806715362 ops=23165900 p=12 *)
Lemma bsim_15132_00 : halts (TM_from_str "1RB1RD_1LC0RA_1RB1LC_1RA0RE_1RD1LF_0LG---_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23165916). vm_cast_no_check (eq_refl (Some true)). Qed.
