(* BSIM7_5723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91473736053604 ops=21150348 p=9 *)
Lemma bsim_5723_00 : halts (TM_from_str "1RB1LF_0LC1RA_1LA0LD_1LE1RD_1LF1RF_1LG0RF_0LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21150364). vm_cast_no_check (eq_refl (Some true)). Qed.
