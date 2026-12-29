(* BSIM7_11587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171089795194 ops=34106428 p=12 *)
Lemma bsim_11587_00 : halts (TM_from_str "1RB---_0LB0RC_1RD1RC_1LE1RG_1LF1LD_1LA0LE_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34106444). vm_cast_no_check (eq_refl (Some true)). Qed.
