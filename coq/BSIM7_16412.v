(* BSIM7_16412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16645812536979 ops=21709406 p=12 *)
Lemma bsim_16412_00 : halts (TM_from_str "1RB1RG_0LB0RC_1RD0RA_1LE1RA_1LF0LE_0RD0LE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21709422). vm_cast_no_check (eq_refl (Some true)). Qed.
