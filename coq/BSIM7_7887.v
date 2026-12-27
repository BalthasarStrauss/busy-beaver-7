(* BSIM7_7887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923329131337 ops=33194281 p=12 *)
Lemma bsim_7887_00 : halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE1LD_1LF1RF_1RA1LG_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
