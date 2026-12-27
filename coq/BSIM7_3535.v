(* BSIM7_3535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63578512370828 ops=29215173 p=12 *)
Lemma bsim_3535_00 : halts (TM_from_str "1RB0LD_0RC1RG_1LC0RD_0RF0LE_1LD1LE_---1RA_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29215189). vm_cast_no_check (eq_refl (Some true)). Qed.
