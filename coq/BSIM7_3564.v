(* BSIM7_3564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=202665996926781 ops=33605828 p=12 *)
Lemma bsim_3564_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD0RE_0LE1LF_1RA1LD_1LG0RB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605844). vm_cast_no_check (eq_refl (Some true)). Qed.
