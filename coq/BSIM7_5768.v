(* BSIM7_5768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151449123703 ops=25665606 p=12 *)
Lemma bsim_5768_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LF0LD_1LE1RG_1LA1RB_0RF1RB_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25665622). vm_cast_no_check (eq_refl (Some true)). Qed.
