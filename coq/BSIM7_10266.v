(* BSIM7_10266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965065601425 ops=43890277 p=12 *)
Lemma bsim_10266_00 : halts (TM_from_str "1RB0RA_1LC0RE_0RD0LB_0LE1LD_1RA0LF_1LG---_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
