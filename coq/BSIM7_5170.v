(* BSIM7_5170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35936901969349 ops=31142554 p=11 *)
Lemma bsim_5170_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LB0LD_0LF---_1RG1RC_1LB1RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 31142570). vm_cast_no_check (eq_refl (Some true)). Qed.
