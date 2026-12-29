(* BSIM7_7500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1304795477896 ops=359107071 p=4 *)
Lemma bsim_7500_00 : halts (TM_from_str "1RB1RF_1LC0RC_1LE0RD_0LF1RC_1RE0LD_1RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 359107087). vm_cast_no_check (eq_refl (Some true)). Qed.
