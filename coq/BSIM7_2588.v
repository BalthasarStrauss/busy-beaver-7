(* BSIM7_2588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76299269992368 ops=27454583 p=12 *)
Lemma bsim_2588_00 : halts (TM_from_str "1RB1LC_1LC0RB_1RA1LD_1LE0LF_0LC0LB_1LG1LE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27454599). vm_cast_no_check (eq_refl (Some true)). Qed.
