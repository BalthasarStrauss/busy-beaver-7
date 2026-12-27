(* BSIM7_8307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63936033768 ops=39056825 p=6 *)
Lemma bsim_8307_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE0LG_1LA0LF_1LE1LC_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39056841). vm_cast_no_check (eq_refl (Some true)). Qed.
