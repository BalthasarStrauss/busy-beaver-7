(* BSIM7_17859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54122659483 ops=24991917 p=12 *)
Lemma bsim_17859_00 : halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_0LG0RA_1LF1RE_---1LD_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24991933). vm_cast_no_check (eq_refl (Some true)). Qed.
