(* BSIM7_15852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15859982285376 ops=21095579 p=9 *)
Lemma bsim_15852_00 : halts (TM_from_str "1RB1LF_1LC1LD_1RA0LD_1LA0RE_0RD1RD_1LG---_0LC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095595). vm_cast_no_check (eq_refl (Some true)). Qed.
