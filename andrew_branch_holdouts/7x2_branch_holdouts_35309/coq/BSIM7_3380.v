(* BSIM7_3380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35149348916 ops=30218043 p=12 *)
Lemma bsim_3380_00 : halts (TM_from_str "1RB---_1LC0LF_1RF1RD_0LE1LD_1RF1RE_1LG0RE_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30218059). vm_cast_no_check (eq_refl (Some true)). Qed.
