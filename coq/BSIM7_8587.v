(* BSIM7_8587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46426222394 ops=29425489 p=9 *)
Lemma bsim_8587_00 : halts (TM_from_str "1RB1RA_0RC1LC_1LD1RF_1LE0LD_0RC0RB_---0RG_0RA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29425505). vm_cast_no_check (eq_refl (Some true)). Qed.
