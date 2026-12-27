(* BSIM7_6795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86334337208 ops=21084392 p=12 *)
Lemma bsim_6795_00 : halts (TM_from_str "1RB0LE_1LC1RB_1RF1LD_1RA0LA_0LG1LF_1RF0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21084408). vm_cast_no_check (eq_refl (Some true)). Qed.
