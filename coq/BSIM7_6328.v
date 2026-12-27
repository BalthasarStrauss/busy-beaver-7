(* BSIM7_6328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87764337473659 ops=31499614 p=12 *)
Lemma bsim_6328_00 : halts (TM_from_str "1RB0RA_1RC0RA_1LD0RG_1LF0LE_0LC1LD_1RA1LE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31499630). vm_cast_no_check (eq_refl (Some true)). Qed.
