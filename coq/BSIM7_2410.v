(* BSIM7_2410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538662367407 ops=33308350 p=12 *)
Lemma bsim_2410_00 : halts (TM_from_str "1RB1RE_1LC1RG_---0LD_1LE0RG_0RA1LF_1LC0LE_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33308366). vm_cast_no_check (eq_refl (Some true)). Qed.
