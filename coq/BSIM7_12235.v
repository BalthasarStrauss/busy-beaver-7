(* BSIM7_12235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14628770576207 ops=39812940 p=8 *)
Lemma bsim_12235_00 : halts (TM_from_str "1RB0RC_1LC0RC_1RF0LD_0RE1LG_0LB---_1RD0RA_0LG1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39812956). vm_cast_no_check (eq_refl (Some true)). Qed.
