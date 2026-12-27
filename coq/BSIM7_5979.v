(* BSIM7_5979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3334196099970 ops=30113277 p=6 *)
Lemma bsim_5979_00 : halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1LC1LE_0LB0RA_---0LG_1RD1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30113293). vm_cast_no_check (eq_refl (Some true)). Qed.
