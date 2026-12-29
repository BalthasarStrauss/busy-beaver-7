(* BSIM7_5869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109890 ops=88783930 p=9 *)
Lemma bsim_5869_00 : halts (TM_from_str "1RB1LD_1LC1LB_0RA1LC_1LE1RD_1RF0LC_---0RG_0LF0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
