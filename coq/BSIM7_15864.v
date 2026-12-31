(* BSIM7_15864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33192942984 ops=22379077 p=12 *)
Lemma bsim_15864_00 : halts (TM_from_str "1RB1LC_0RC0RA_0LD1RF_1LE1LC_1RA1LD_1RG0LB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
