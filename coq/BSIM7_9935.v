(* BSIM7_9935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3085307672922 ops=43420600 p=2 *)
Lemma bsim_9935_00 : halts (TM_from_str "1RB0RE_1LC0RA_---1LD_0RA1LB_1RA0LF_1LE0LG_1LF1RF") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 43420616). vm_cast_no_check (eq_refl (Some true)). Qed.
