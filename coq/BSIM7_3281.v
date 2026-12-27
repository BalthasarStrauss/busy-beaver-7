(* BSIM7_3281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63426388593747 ops=35113340 p=12 *)
Lemma bsim_3281_00 : halts (TM_from_str "1RB0RA_0LC0LG_1LD1LC_1RE0LB_0LF1LE_1RA1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35113356). vm_cast_no_check (eq_refl (Some true)). Qed.
