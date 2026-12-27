(* BSIM7_6173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2051858778396 ops=32477552 p=12 *)
Lemma bsim_6173_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LF0LD_0LE0LB_1RA1RG_0LE0RD_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32477568). vm_cast_no_check (eq_refl (Some true)). Qed.
