(* BSIM7_12181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22777047924027 ops=33152765 p=12 *)
Lemma bsim_12181_00 : halts (TM_from_str "1RB0LB_1LC0RB_0LF0LD_1LE1RD_1LA0LG_0RF1RB_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33152781). vm_cast_no_check (eq_refl (Some true)). Qed.
