(* BSIM7_15254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1257799173198 ops=26302892 p=4 *)
Lemma bsim_15254_00 : halts (TM_from_str "1RB1LG_1LC0RE_1RA0LD_0LE1LF_0RF1LA_0LB1RA_---0LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26302908). vm_cast_no_check (eq_refl (Some true)). Qed.
