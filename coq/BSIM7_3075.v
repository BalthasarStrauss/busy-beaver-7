(* BSIM7_3075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38298365244 ops=36754729 p=6 *)
Lemma bsim_3075_00 : halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_1RG0RB_1RB0RD_0RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36754745). vm_cast_no_check (eq_refl (Some true)). Qed.
