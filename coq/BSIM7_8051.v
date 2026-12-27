(* BSIM7_8051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773956105532 ops=29471585 p=12 *)
Lemma bsim_8051_00 : halts (TM_from_str "1RB0LE_1LC0RG_0RD0LC_0LB0LE_1RF---_0RA0RE_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
