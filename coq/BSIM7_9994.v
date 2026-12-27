(* BSIM7_9994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572000757820 ops=43740786 p=12 *)
Lemma bsim_9994_00 : halts (TM_from_str "1RB0RC_1LC0RG_0LF0RD_0LG1LE_0LF0LE_1RG1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
