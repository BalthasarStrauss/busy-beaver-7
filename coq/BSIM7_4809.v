(* BSIM7_4809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656153848901 ops=27291246 p=12 *)
Lemma bsim_4809_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LF0LD_0LE0LB_1RA1RE_0RE1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27291262). vm_cast_no_check (eq_refl (Some true)). Qed.
