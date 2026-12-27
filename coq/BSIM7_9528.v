(* BSIM7_9528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299742138897206 ops=42639997 p=10 *)
Lemma bsim_9528_00 : halts (TM_from_str "1RB0LF_0LB0RC_1RD---_0RE0RB_1LE1RA_0LG0LG_1LA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42640013). vm_cast_no_check (eq_refl (Some true)). Qed.
