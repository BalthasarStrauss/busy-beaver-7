(* BSIM7_2887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123697913 ops=26147761 p=12 *)
Lemma bsim_2887_00 : halts (TM_from_str "1RB0LG_1LC1RD_0LE1RD_1LF0RB_1LG0LD_1RA1LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
