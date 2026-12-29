(* BSIM7_13910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33399483283 ops=22986042 p=12 *)
Lemma bsim_13910_00 : halts (TM_from_str "1RB1LA_1LC0RD_---1LD_0LE0RF_1RD1RA_1LG1LE_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22986058). vm_cast_no_check (eq_refl (Some true)). Qed.
