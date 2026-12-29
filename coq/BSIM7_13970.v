(* BSIM7_13970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4933463328525 ops=21985485 p=12 *)
Lemma bsim_13970_00 : halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_0LE0LF_1RF0LG_1RF0LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21985501). vm_cast_no_check (eq_refl (Some true)). Qed.
