(* BSIM7_10462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255245147786 ops=44609560 p=12 *)
Lemma bsim_10462_00 : halts (TM_from_str "1RB1RG_1LC0RA_0LG0LD_1RE0LE_0RF1RB_1LB0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44609576). vm_cast_no_check (eq_refl (Some true)). Qed.
