(* BSIM7_1650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78594796594 ops=22469192 p=12 *)
Lemma bsim_1650_00 : halts (TM_from_str "1RB1LE_1LC1LF_1RG1LD_1RA0RA_0LB0LD_0LA1RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22469208). vm_cast_no_check (eq_refl (Some true)). Qed.
