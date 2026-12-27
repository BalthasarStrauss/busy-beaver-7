(* BSIM7_4797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151405885627 ops=26188580 p=12 *)
Lemma bsim_4797_00 : halts (TM_from_str "1RB1LG_1RC1LD_1LD0RG_1RE0LD_0RF0RA_0LF1LD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26188596). vm_cast_no_check (eq_refl (Some true)). Qed.
