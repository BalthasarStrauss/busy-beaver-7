(* BSIM7_4424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160804369197 ops=23614705 p=9 *)
Lemma bsim_4424_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1RE1LD_0LF0RE_0RA0LG_0LB0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.
