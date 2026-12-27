(* BSIM7_10818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10592347417971 ops=45412927 p=9 *)
Lemma bsim_10818_00 : halts (TM_from_str "1RB1LD_1LC0RC_1RF1RA_---1LE_0LB0LG_0RF0RC_0LE0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45412943). vm_cast_no_check (eq_refl (Some true)). Qed.
