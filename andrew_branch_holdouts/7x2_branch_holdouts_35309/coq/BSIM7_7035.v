(* BSIM7_7035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12427840192 ops=249142384 p=12 *)
Lemma bsim_7035_00 : halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RG---_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 249142400). vm_cast_no_check (eq_refl (Some true)). Qed.
