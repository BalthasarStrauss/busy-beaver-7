(* BSIM7_5776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72202220025 ops=26430239 p=12 *)
Lemma bsim_5776_00 : halts (TM_from_str "1RB1RF_0LC0RA_1LC0LD_1RE0LE_1LA1LG_---1RG_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26430255). vm_cast_no_check (eq_refl (Some true)). Qed.
