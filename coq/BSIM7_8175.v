(* BSIM7_8175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100936604420 ops=37959734 p=12 *)
Lemma bsim_8175_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RE1LD_1RA0LF_---0LD_1RF0RG_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37959750). vm_cast_no_check (eq_refl (Some true)). Qed.
