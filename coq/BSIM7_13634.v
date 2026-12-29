(* BSIM7_13634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209583837 ops=22292969 p=12 *)
Lemma bsim_13634_00 : halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_1RA1LA_0RG0LD_1RA1LE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
