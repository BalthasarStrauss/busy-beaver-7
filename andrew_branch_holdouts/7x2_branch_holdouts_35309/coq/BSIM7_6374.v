(* BSIM7_6374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26126033528 ops=115857589 p=2 *)
Lemma bsim_6374_00 : halts (TM_from_str "1RB0LD_1RC0RF_1RD0RB_1LE0RC_0LA0LD_1RG---_0LG1LD") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857605). vm_cast_no_check (eq_refl (Some true)). Qed.
