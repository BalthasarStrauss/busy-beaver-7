(* BSIM7_13357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188938075 ops=26450485 p=12 *)
Lemma bsim_13357_00 : halts (TM_from_str "1RB1RE_0LC0RG_1RD1LC_0RF1LE_0LF0LD_1RB1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
