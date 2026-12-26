(* BSIM7_1531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34118130533405 ops=20736212 p=12 *)
Lemma bsim_1531_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE0LG_1RC0LA_---1RA_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20736228). vm_cast_no_check (eq_refl (Some true)). Qed.
