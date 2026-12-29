(* BSIM7_2096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21716699564 ops=8439609 p=12 *)
Lemma bsim_2096_00 : halts (TM_from_str "1RB1RC_1LC1RF_0RD0RA_1LE0RE_1LF0LG_0RA1LD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8439625). vm_cast_no_check (eq_refl (Some true)). Qed.
