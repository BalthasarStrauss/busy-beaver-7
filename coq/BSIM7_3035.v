(* BSIM7_3035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34436454187 ops=34245506 p=12 *)
Lemma bsim_3035_00 : halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_0LE1LC_1RA0LD_---1RG_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34245522). vm_cast_no_check (eq_refl (Some true)). Qed.
