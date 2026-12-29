(* BSIM7_14435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27832380939979 ops=22228435 p=12 *)
Lemma bsim_14435_00 : halts (TM_from_str "1RB0RE_0RC1RG_1LD---_1LE0LC_0LF1LD_1LA0RA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22228451). vm_cast_no_check (eq_refl (Some true)). Qed.
