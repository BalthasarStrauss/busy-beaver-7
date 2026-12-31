(* BSIM7_16059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109951278121951 ops=21637309 p=12 *)
Lemma bsim_16059_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RD_1RE---_1RG1LF_1LA0LE_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21637325). vm_cast_no_check (eq_refl (Some true)). Qed.
