(* BSIM7_11882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7440188242487 ops=31934097 p=8 *)
Lemma bsim_11882_00 : halts (TM_from_str "1RB0RC_0RC0RA_1LD0RF_1LE---_1LF1LD_1RG0LG_0LB0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31934113). vm_cast_no_check (eq_refl (Some true)). Qed.
