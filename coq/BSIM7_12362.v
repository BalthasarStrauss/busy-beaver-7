(* BSIM7_12362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672572600103 ops=34103007 p=7 *)
Lemma bsim_12362_00 : halts (TM_from_str "1RB1RE_1LC---_1RA0LD_0LE1LB_0RF1LG_0LG0LG_1LC0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
