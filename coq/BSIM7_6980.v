(* BSIM7_6980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28093485959978 ops=27025501 p=12 *)
Lemma bsim_6980_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0LD_1LE1RB_0LF0LE_1LC1LG_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27025517). vm_cast_no_check (eq_refl (Some true)). Qed.
