(* BSIM7_13261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61212529825404 ops=39670212 p=12 *)
Lemma bsim_13261_00 : halts (TM_from_str "1RB1RB_0LC0RE_1LA1LD_1LC0LD_1LG1RF_0RA1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39670228). vm_cast_no_check (eq_refl (Some true)). Qed.
