(* BSIM7_1011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71679670245562 ops=37109024 p=9 *)
Lemma bsim_1011_00 : halts (TM_from_str "1RB1RE_0RC---_1LD0RG_0RA0LE_0LF1LG_1RA1RC_0RD0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37109040). vm_cast_no_check (eq_refl (Some true)). Qed.
