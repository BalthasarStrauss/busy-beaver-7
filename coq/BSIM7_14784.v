(* BSIM7_14784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27805820726720 ops=24101897 p=12 *)
Lemma bsim_14784_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA1LC_1LE0RA_1LF0RE_0LA0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24101913). vm_cast_no_check (eq_refl (Some true)). Qed.
