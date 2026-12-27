(* BSIM7_4241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7474870828196 ops=31303589 p=8 *)
Lemma bsim_4241_00 : halts (TM_from_str "1RB---_0LC0LG_1RF1LD_1LE0RD_1LB0LD_0RF1RD_1RD0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31303605). vm_cast_no_check (eq_refl (Some true)). Qed.
