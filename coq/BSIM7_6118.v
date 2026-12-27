(* BSIM7_6118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53899836636841 ops=24160029 p=12 *)
Lemma bsim_6118_00 : halts (TM_from_str "1RB0LF_1RC---_1LD0LG_1RE1RD_1LA0RD_1LC0LD_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24160045). vm_cast_no_check (eq_refl (Some true)). Qed.
