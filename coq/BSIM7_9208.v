(* BSIM7_9208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112056409069 ops=40275124 p=12 *)
Lemma bsim_9208_00 : halts (TM_from_str "1RB1RG_1RC0RA_0LD1RE_1LE1LD_1RC0LF_1LA0RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40275140). vm_cast_no_check (eq_refl (Some true)). Qed.
