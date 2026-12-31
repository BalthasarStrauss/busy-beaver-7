(* BSIM7_16316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16206565672395 ops=21297318 p=7 *)
Lemma bsim_16316_00 : halts (TM_from_str "1RB0LE_0RC1RG_1LD1RB_1LA1RA_1LF0LC_1LC---_1LF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21297334). vm_cast_no_check (eq_refl (Some true)). Qed.
