(* BSIM7_7305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73519198961 ops=31722009 p=12 *)
Lemma bsim_7305_00 : halts (TM_from_str "1RB0RC_1LC0RA_0LG0LD_1LE---_1RF1LA_0RB1RE_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31722025). vm_cast_no_check (eq_refl (Some true)). Qed.
