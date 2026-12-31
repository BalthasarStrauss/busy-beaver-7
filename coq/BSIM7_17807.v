(* BSIM7_17807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15687237057460 ops=22435374 p=12 *)
Lemma bsim_17807_00 : halts (TM_from_str "1RB0RF_0RC0RE_1RD0RG_1LE0LD_1RF0LD_1RA1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22435390). vm_cast_no_check (eq_refl (Some true)). Qed.
