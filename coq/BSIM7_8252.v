(* BSIM7_8252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89326341979643 ops=38651184 p=6 *)
Lemma bsim_8252_00 : halts (TM_from_str "1RB0RD_1RC0LB_0RD1RE_1LD1LB_1RF0RA_1RA0RG_---1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38651200). vm_cast_no_check (eq_refl (Some true)). Qed.
