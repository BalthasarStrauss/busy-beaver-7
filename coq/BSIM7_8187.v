(* BSIM7_8187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509441946268 ops=38260629 p=6 *)
Lemma bsim_8187_00 : halts (TM_from_str "1RB0LE_1LC0RE_0RC0LD_1LA0LG_1LF0RA_1RA0LB_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38260645). vm_cast_no_check (eq_refl (Some true)). Qed.
