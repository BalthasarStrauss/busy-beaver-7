(* BSIM7_16070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59898009877462 ops=23006123 p=12 *)
Lemma bsim_16070_00 : halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RA1LE_1LF0RC_0RF1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006139). vm_cast_no_check (eq_refl (Some true)). Qed.
