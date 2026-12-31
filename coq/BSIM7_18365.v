(* BSIM7_18365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23456986265510 ops=22928521 p=10 *)
Lemma bsim_18365_00 : halts (TM_from_str "1RB0RG_1LC0RA_0LE0LD_1RE1LB_1LF---_1RA0LG_0LF1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22928537). vm_cast_no_check (eq_refl (Some true)). Qed.
