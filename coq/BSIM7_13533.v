(* BSIM7_13533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23571815094992 ops=25918601 p=8 *)
Lemma bsim_13533_00 : halts (TM_from_str "1RB1LF_1RC0RC_0LD1RD_1RF0LE_0LD1LE_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25918617). vm_cast_no_check (eq_refl (Some true)). Qed.
