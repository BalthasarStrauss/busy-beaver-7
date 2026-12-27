(* BSIM7_3074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38298370922 ops=36754729 p=6 *)
Lemma bsim_3074_00 : halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_0RG0RB_1RB0RD_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36754745). vm_cast_no_check (eq_refl (Some true)). Qed.
