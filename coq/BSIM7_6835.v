(* BSIM7_6835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891101860941 ops=25216847 p=12 *)
Lemma bsim_6835_00 : halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1RA0LG_0RF0RC_0LD1RD_1LG1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
