(* BSIM7_2813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134481498319059 ops=35243889 p=12 *)
Lemma bsim_2813_00 : halts (TM_from_str "1RB0LG_1LB1RC_0RD0LD_1LF1RE_1LC0RE_1RE1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243905). vm_cast_no_check (eq_refl (Some true)). Qed.
