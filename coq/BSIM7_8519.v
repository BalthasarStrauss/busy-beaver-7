(* BSIM7_8519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32746843498065 ops=20476659 p=12 *)
Lemma bsim_8519_00 : halts (TM_from_str "1RB0RE_0RC1RF_1RD1RB_1LE0LD_1RA0LD_1RG---_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20476675). vm_cast_no_check (eq_refl (Some true)). Qed.
