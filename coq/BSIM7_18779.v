(* BSIM7_18779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23860829298406 ops=24878812 p=12 *)
Lemma bsim_18779_00 : halts (TM_from_str "1RB1LD_0LC0RE_1RA1LD_1LB0LF_0RB0RA_1LD1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24878828). vm_cast_no_check (eq_refl (Some true)). Qed.
