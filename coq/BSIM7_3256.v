(* BSIM7_3256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85163099015545 ops=32385220 p=12 *)
Lemma bsim_3256_00 : halts (TM_from_str "1RB0LD_1RC1LG_0RD0RC_1LE1LB_1LF---_1RA1LF_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32385236). vm_cast_no_check (eq_refl (Some true)). Qed.
