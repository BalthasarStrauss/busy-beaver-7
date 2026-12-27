(* BSIM7_9850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281475261933551 ops=43122849 p=12 *)
Lemma bsim_9850_00 : halts (TM_from_str "1RB0LE_1RC1RF_1RD1RG_1LA---_1RA1LA_1LE0RC_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43122865). vm_cast_no_check (eq_refl (Some true)). Qed.
