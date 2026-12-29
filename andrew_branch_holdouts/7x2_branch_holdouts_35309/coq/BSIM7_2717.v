(* BSIM7_2717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14577774029 ops=21079955 p=12 *)
Lemma bsim_2717_00 : halts (TM_from_str "1RB---_1LC1RB_1LF0LD_1RE1LD_1RE0RB_1RD1LG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21079971). vm_cast_no_check (eq_refl (Some true)). Qed.
