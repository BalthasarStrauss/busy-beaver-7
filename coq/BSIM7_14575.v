(* BSIM7_14575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41247004936248 ops=20882822 p=12 *)
Lemma bsim_14575_00 : halts (TM_from_str "1RB1RD_1LC0RA_1RD1LC_1RA1LE_0LF0LD_---0LG_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20882838). vm_cast_no_check (eq_refl (Some true)). Qed.
