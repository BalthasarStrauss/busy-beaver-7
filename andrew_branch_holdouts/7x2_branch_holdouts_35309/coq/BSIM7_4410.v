(* BSIM7_4410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724266005483 ops=51975272 p=12 *)
Lemma bsim_4410_00 : halts (TM_from_str "1RB0LB_1LC0RG_0LC0LD_0RE1LC_0LF---_1LA0RD_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51975288). vm_cast_no_check (eq_refl (Some true)). Qed.
