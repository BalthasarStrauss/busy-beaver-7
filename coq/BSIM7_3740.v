(* BSIM7_3740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37068504201547 ops=30099959 p=12 *)
Lemma bsim_3740_00 : halts (TM_from_str "1RB0RE_1RC1LD_0LD0LC_1RD1RE_1LF0RG_---1LC_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30099975). vm_cast_no_check (eq_refl (Some true)). Qed.
