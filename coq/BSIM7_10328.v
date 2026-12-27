(* BSIM7_10328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130310142555308 ops=44039016 p=12 *)
Lemma bsim_10328_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD1LC_1RA1LB_0LB1LF_0LG---_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44039032). vm_cast_no_check (eq_refl (Some true)). Qed.
