(* BSIM7_6334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169008581343227 ops=32164665 p=6 *)
Lemma bsim_6334_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1RE1RA_1LA0RE_1RE1LG_---1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32164681). vm_cast_no_check (eq_refl (Some true)). Qed.
