(* BSIM7_4411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35203490274982 ops=22182941 p=12 *)
Lemma bsim_4411_00 : halts (TM_from_str "1RB0LC_1LA---_1RD0RF_0LE1LD_0LF1LD_1RG0LA_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22182957). vm_cast_no_check (eq_refl (Some true)). Qed.
