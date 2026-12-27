(* BSIM7_9312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568834667 ops=41728003 p=12 *)
Lemma bsim_9312_00 : halts (TM_from_str "1RB1RA_0RC1RG_0LD---_1LE0LE_1RF1LD_1LE1RB_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41728019). vm_cast_no_check (eq_refl (Some true)). Qed.
