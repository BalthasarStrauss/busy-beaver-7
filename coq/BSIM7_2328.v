(* BSIM7_2328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51376227128 ops=32438953 p=12 *)
Lemma bsim_2328_00 : halts (TM_from_str "1RB1LC_0RC0LE_1RD0LA_1LB1RC_0RC1LF_---1LG_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32438969). vm_cast_no_check (eq_refl (Some true)). Qed.
