(* BSIM7_7820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851499891523 ops=31642522 p=12 *)
Lemma bsim_7820_00 : halts (TM_from_str "1RB1LA_1LA1LC_---0LD_0LE1LB_1LF0LE_1RG0RA_0RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31642538). vm_cast_no_check (eq_refl (Some true)). Qed.
