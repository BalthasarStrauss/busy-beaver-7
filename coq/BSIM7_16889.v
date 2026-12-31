(* BSIM7_16889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261913606192 ops=23322665 p=12 *)
Lemma bsim_16889_00 : halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1LE0RA_1RB0RD_1LB0RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322681). vm_cast_no_check (eq_refl (Some true)). Qed.
