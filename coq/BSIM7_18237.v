(* BSIM7_18237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39230709292 ops=22292969 p=12 *)
Lemma bsim_18237_00 : halts (TM_from_str "1RB0RC_1LC1RG_0LD1LC_1RE1LA_0LF1RD_---1RA_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
