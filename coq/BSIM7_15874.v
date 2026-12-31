(* BSIM7_15874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37745970099668 ops=23397762 p=9 *)
Lemma bsim_15874_00 : halts (TM_from_str "1RB0RE_1LC1RF_---1LD_1RE1LE_1RA0LE_1RG0RA_1RA1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23397778). vm_cast_no_check (eq_refl (Some true)). Qed.
