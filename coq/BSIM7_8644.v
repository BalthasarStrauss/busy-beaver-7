(* BSIM7_8644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140925136909353 ops=37563889 p=12 *)
Lemma bsim_8644_00 : halts (TM_from_str "1RB0LD_1RC0LA_0RD1RG_1LE1RF_1RA0LD_1LB---_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37563905). vm_cast_no_check (eq_refl (Some true)). Qed.
