(* BSIM7_9793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176242023336808 ops=42922216 p=12 *)
Lemma bsim_9793_00 : halts (TM_from_str "1RB1LD_0LB0RC_1RD0RF_1LE1LD_1RC0LD_0RG1RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42922232). vm_cast_no_check (eq_refl (Some true)). Qed.
