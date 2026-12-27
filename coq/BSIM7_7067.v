(* BSIM7_7067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27363284746389 ops=37142751 p=4 *)
Lemma bsim_7067_00 : halts (TM_from_str "1RB0LD_1RC1RD_0RD1RG_1LE0RA_0LF0RA_0RB0LA_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 37142767). vm_cast_no_check (eq_refl (Some true)). Qed.
