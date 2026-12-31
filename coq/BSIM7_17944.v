(* BSIM7_17944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22448943316548 ops=21448336 p=12 *)
Lemma bsim_17944_00 : halts (TM_from_str "1RB---_1RC1LB_1LD0LD_0LF0LE_1RA1LC_1RG1RE_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21448352). vm_cast_no_check (eq_refl (Some true)). Qed.
