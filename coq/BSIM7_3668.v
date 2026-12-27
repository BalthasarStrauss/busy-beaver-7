(* BSIM7_3668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15227637989433 ops=22574121 p=9 *)
Lemma bsim_3668_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LD0RA_0LE1LC_1LF0LG_1LA1RD_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22574137). vm_cast_no_check (eq_refl (Some true)). Qed.
