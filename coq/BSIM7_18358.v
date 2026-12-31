(* BSIM7_18358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124318732678500 ops=22457206 p=12 *)
Lemma bsim_18358_00 : halts (TM_from_str "1RB1RC_1LA0RA_1LF0RD_0LE1RE_1LB1LC_1LB1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22457222). vm_cast_no_check (eq_refl (Some true)). Qed.
