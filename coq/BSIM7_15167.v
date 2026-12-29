(* BSIM7_15167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41660376360530 ops=26172287 p=12 *)
Lemma bsim_15167_00 : halts (TM_from_str "1RB0RG_0RC1RE_1LD1RB_1LE0LE_1RF0LE_1RA1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26172303). vm_cast_no_check (eq_refl (Some true)). Qed.
