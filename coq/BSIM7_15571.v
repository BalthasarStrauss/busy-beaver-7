(* BSIM7_15571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27805815534172 ops=24101897 p=12 *)
Lemma bsim_15571_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LE0RA_1LF0RE_0LA1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24101913). vm_cast_no_check (eq_refl (Some true)). Qed.
