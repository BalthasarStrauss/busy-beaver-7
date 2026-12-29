(* BSIM7_14855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31760812259 ops=21777820 p=6 *)
Lemma bsim_14855_00 : halts (TM_from_str "1RB0LD_0LC0RA_1LG1LD_1RA1RE_0RD1RF_1LG---_0RB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21777836). vm_cast_no_check (eq_refl (Some true)). Qed.
