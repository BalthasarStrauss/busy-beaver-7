(* BSIM7_3490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18140059627975 ops=23117738 p=8 *)
Lemma bsim_3490_00 : halts (TM_from_str "1RB0LE_1RC1RA_0LD1RG_1LA1LD_---0LF_1LB1LA_0RB0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23117754). vm_cast_no_check (eq_refl (Some true)). Qed.
