(* BSIM7_18430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68223945434704 ops=22312487 p=12 *)
Lemma bsim_18430_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_0LE1LD_1LB0LG_1LB1LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22312503). vm_cast_no_check (eq_refl (Some true)). Qed.
