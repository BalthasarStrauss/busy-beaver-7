(* BSIM7_5270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48050276294544 ops=29898494 p=12 *)
Lemma bsim_5270_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LD1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29898510). vm_cast_no_check (eq_refl (Some true)). Qed.
