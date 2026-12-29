(* BSIM7_1635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=936428386534 ops=3785355 p=12 *)
Lemma bsim_1635_00 : halts (TM_from_str "1RB0RG_1LC1LE_0LF0RD_---0LE_1LB0LA_1LG0LC_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3785371). vm_cast_no_check (eq_refl (Some true)). Qed.
