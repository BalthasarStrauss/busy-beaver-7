(* BSIM7_6096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259450 ops=22278223 p=12 *)
Lemma bsim_6096_00 : halts (TM_from_str "1RB1LC_1LA0RA_1RC0LD_1RF1LE_0LF1LG_1LA0RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22278239). vm_cast_no_check (eq_refl (Some true)). Qed.
