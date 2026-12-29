(* BSIM7_6989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121138913320 ops=231440643 p=4 *)
Lemma bsim_6989_00 : halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB0RG_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 231440659). vm_cast_no_check (eq_refl (Some true)). Qed.
