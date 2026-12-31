(* BSIM7_15784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10661763586117 ops=22600836 p=12 *)
Lemma bsim_15784_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD0LF_1LB1LG_1RA0RB_1RB0RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22600852). vm_cast_no_check (eq_refl (Some true)). Qed.
