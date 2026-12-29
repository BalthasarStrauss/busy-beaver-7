(* BSIM7_6171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109484801750805 ops=94718176 p=9 *)
Lemma bsim_6171_00 : halts (TM_from_str "1RB0RF_1LC0RE_0LE1LD_1LC0LB_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 94718192). vm_cast_no_check (eq_refl (Some true)). Qed.
