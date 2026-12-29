(* BSIM7_14968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45371295606 ops=24286402 p=12 *)
Lemma bsim_14968_00 : halts (TM_from_str "1RB1LC_1LC---_1LA0LD_1LE1RF_1LF1RA_0RD1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24286418). vm_cast_no_check (eq_refl (Some true)). Qed.
