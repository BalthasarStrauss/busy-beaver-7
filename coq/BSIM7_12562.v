(* BSIM7_12562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737731646266 ops=38338860 p=12 *)
Lemma bsim_12562_00 : halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LC0LE_1LA0LF_---1LG_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338876). vm_cast_no_check (eq_refl (Some true)). Qed.
