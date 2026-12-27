(* BSIM7_5054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=321190106551905 ops=32842608 p=12 *)
Lemma bsim_5054_00 : halts (TM_from_str "1RB1LC_1LC0RB_0LE0LD_1LA1LF_1RB0RE_1LD0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32842624). vm_cast_no_check (eq_refl (Some true)). Qed.
