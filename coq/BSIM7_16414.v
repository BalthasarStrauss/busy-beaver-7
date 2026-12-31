(* BSIM7_16414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217333790360 ops=21713438 p=12 *)
Lemma bsim_16414_00 : halts (TM_from_str "1RB0RE_1LC0LD_1RD1LB_1LB0RE_1RD1RF_1RG0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21713454). vm_cast_no_check (eq_refl (Some true)). Qed.
