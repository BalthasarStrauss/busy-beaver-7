(* BSIM7_2566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104320006172872 ops=24849045 p=12 *)
Lemma bsim_2566_00 : halts (TM_from_str "1RB0RE_1LC---_0LG1LD_0LE1LB_0RF0RE_1LB1RA_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24849061). vm_cast_no_check (eq_refl (Some true)). Qed.
