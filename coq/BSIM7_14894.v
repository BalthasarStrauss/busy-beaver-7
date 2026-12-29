(* BSIM7_14894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20450851287 ops=26072642 p=12 *)
Lemma bsim_14894_00 : halts (TM_from_str "1RB0LC_1LA0LF_1RD1LG_0RE0RA_1LB0RE_---1LC_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26072658). vm_cast_no_check (eq_refl (Some true)). Qed.
