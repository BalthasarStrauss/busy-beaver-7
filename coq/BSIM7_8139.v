(* BSIM7_8139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179164942831243 ops=36404114 p=12 *)
Lemma bsim_8139_00 : halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LB1LG_1LA1RC_1RB0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36404130). vm_cast_no_check (eq_refl (Some true)). Qed.
