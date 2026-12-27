(* BSIM7_4087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279509742770 ops=30293332 p=12 *)
Lemma bsim_4087_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1RD_1LE1RA_1LF0LD_1LA---_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
