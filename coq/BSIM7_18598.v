(* BSIM7_18598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58826856579 ops=23789103 p=12 *)
Lemma bsim_18598_00 : halts (TM_from_str "1RB---_1RC1RF_0LD0RB_0LE1LD_1LF1LA_1RB0LG_0RC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23789119). vm_cast_no_check (eq_refl (Some true)). Qed.
