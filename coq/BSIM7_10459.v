(* BSIM7_10459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153906541543938 ops=44598875 p=12 *)
Lemma bsim_10459_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0LD_1RE0RA_1LC0RC_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44598891). vm_cast_no_check (eq_refl (Some true)). Qed.
