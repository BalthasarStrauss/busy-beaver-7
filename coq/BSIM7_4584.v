(* BSIM7_4584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145556587459 ops=29194090 p=12 *)
Lemma bsim_4584_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF0RD_1LG0LE_1LB0LD_1LA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.
