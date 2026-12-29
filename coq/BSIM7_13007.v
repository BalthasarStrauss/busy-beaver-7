(* BSIM7_13007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2485047318574 ops=26383855 p=8 *)
Lemma bsim_13007_00 : halts (TM_from_str "1RB0RA_0RC0RE_1LD0RE_1LE---_1RA1LF_0RG0LG_1LF0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26383871). vm_cast_no_check (eq_refl (Some true)). Qed.
