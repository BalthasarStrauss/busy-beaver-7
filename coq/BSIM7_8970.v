(* BSIM7_8970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84442660797013 ops=41243799 p=12 *)
Lemma bsim_8970_00 : halts (TM_from_str "1RB0RE_1RC1RA_0LD0RF_1LE1LD_0LF0LD_0RA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41243815). vm_cast_no_check (eq_refl (Some true)). Qed.
