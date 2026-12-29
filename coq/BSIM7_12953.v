(* BSIM7_12953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2588069538734 ops=20898400 p=12 *)
Lemma bsim_12953_00 : halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LE0RA_1RB0LF_1LG0LD_1LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20898416). vm_cast_no_check (eq_refl (Some true)). Qed.
