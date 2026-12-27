(* BSIM7_9313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200043048722244 ops=41734460 p=12 *)
Lemma bsim_9313_00 : halts (TM_from_str "1RB1RF_1LC1RD_1LA0LC_0RE0LG_1RA0RF_1RE1RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41734476). vm_cast_no_check (eq_refl (Some true)). Qed.
