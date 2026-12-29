(* BSIM7_1658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11440585261 ops=474727099 p=12 *)
Lemma bsim_1658_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1RG1LC_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 474727115). vm_cast_no_check (eq_refl (Some true)). Qed.
