(* BSIM7_10557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35465293924115 ops=22269101 p=12 *)
Lemma bsim_10557_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LD1LA_1RG0RE_1LB1RE_0LD0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22269117). vm_cast_no_check (eq_refl (Some true)). Qed.
