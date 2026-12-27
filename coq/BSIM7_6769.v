(* BSIM7_6769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=379071318283455 ops=35335896 p=12 *)
Lemma bsim_6769_00 : halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1RE1LC_0LE0LF_1LA1RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35335912). vm_cast_no_check (eq_refl (Some true)). Qed.
