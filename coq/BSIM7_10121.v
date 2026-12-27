(* BSIM7_10121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215934437410 ops=29829176 p=12 *)
Lemma bsim_10121_00 : halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RA1LC_1RF0RG_1RA0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29829192). vm_cast_no_check (eq_refl (Some true)). Qed.
