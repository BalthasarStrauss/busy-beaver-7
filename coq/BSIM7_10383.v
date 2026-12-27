(* BSIM7_10383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34910310652 ops=44307778 p=8 *)
Lemma bsim_10383_00 : halts (TM_from_str "1RB1RA_1LC0RD_1LF0LD_0LE0RA_1LB---_1LG1RA_0RD1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44307794). vm_cast_no_check (eq_refl (Some true)). Qed.
