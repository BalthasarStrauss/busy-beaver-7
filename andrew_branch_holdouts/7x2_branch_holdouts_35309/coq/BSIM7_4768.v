(* BSIM7_4768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104496133950 ops=58443144 p=12 *)
Lemma bsim_4768_00 : halts (TM_from_str "1RB1RG_0LC0RG_0LD1LC_1RE1LG_1RF---_0LE0RA_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58443160). vm_cast_no_check (eq_refl (Some true)). Qed.
