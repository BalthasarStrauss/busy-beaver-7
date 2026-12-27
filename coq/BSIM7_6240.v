(* BSIM7_6240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216839964660359 ops=37963044 p=9 *)
Lemma bsim_6240_00 : halts (TM_from_str "1RB0RG_1LC0RD_0LD0LD_1RA1LE_0LF---_0LB1LB_0RA1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37963060). vm_cast_no_check (eq_refl (Some true)). Qed.
