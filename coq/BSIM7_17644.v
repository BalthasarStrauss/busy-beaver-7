(* BSIM7_17644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20405234369274 ops=22396330 p=12 *)
Lemma bsim_17644_00 : halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1LA0LD_1RF0RF_0RG0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22396346). vm_cast_no_check (eq_refl (Some true)). Qed.
