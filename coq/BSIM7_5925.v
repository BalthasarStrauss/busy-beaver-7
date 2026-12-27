(* BSIM7_5925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=620251550639 ops=21384510 p=8 *)
Lemma bsim_5925_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0LC_1LC1RB_1RF0RG_0RB0RA_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21384526). vm_cast_no_check (eq_refl (Some true)). Qed.
