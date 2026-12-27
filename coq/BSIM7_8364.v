(* BSIM7_8364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509452610591 ops=39285376 p=6 *)
Lemma bsim_8364_00 : halts (TM_from_str "1RB0LF_0LB0RC_1RD1RE_0LC0RF_1LA---_1RG0LE_1LD0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39285392). vm_cast_no_check (eq_refl (Some true)). Qed.
