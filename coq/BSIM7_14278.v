(* BSIM7_14278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91254526518 ops=24794141 p=12 *)
Lemma bsim_14278_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD---_1LE1LD_1RG0LF_0LE0RC_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24794157). vm_cast_no_check (eq_refl (Some true)). Qed.
