(* BSIM7_13632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39220138213 ops=22292969 p=12 *)
Lemma bsim_13632_00 : halts (TM_from_str "1RB0RC_1LC1RF_0LD1LC_1RE1LA_1RB1RD_0RG0LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
