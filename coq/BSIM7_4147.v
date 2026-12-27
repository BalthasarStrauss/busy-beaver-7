(* BSIM7_4147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754187567682 ops=20235289 p=10 *)
Lemma bsim_4147_00 : halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_1LE1LD_1RA---_1RA1LG_0RB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20235305). vm_cast_no_check (eq_refl (Some true)). Qed.
