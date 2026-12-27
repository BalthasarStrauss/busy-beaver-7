(* BSIM7_6618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20445413148608 ops=36197461 p=12 *)
Lemma bsim_6618_00 : halts (TM_from_str "1RB0RB_1LC1RE_1RE0LD_1LC1LD_0RG0RF_1RA0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36197477). vm_cast_no_check (eq_refl (Some true)). Qed.
