(* BSIM7_3905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29719987789714 ops=21283814 p=12 *)
Lemma bsim_3905_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC1LG_0LF---_1RF0LC_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21283830). vm_cast_no_check (eq_refl (Some true)). Qed.
