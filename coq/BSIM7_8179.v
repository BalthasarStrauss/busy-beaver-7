(* BSIM7_8179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62856013142596 ops=38033400 p=12 *)
Lemma bsim_8179_00 : halts (TM_from_str "1RB0LD_1RC0RB_0LA0LF_1LE0RD_1LF0LG_1LC0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38033416). vm_cast_no_check (eq_refl (Some true)). Qed.
