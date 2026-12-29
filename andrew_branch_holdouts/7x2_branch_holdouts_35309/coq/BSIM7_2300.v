(* BSIM7_2300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14001149387 ops=13700015 p=12 *)
Lemma bsim_2300_00 : halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LB0RG_1RF1RE_1LA1RA_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13700031). vm_cast_no_check (eq_refl (Some true)). Qed.
