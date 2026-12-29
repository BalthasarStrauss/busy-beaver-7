(* BSIM7_7507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=429582117618 ops=359819806 p=8 *)
Lemma bsim_7507_00 : halts (TM_from_str "1RB0LE_1LC0RB_1RD0LD_1LA1RB_0LE0LF_0LG1LA_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 359819822). vm_cast_no_check (eq_refl (Some true)). Qed.
