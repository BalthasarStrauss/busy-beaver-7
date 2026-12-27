(* BSIM7_3729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98459848063938 ops=28960184 p=7 *)
Lemma bsim_3729_00 : halts (TM_from_str "1RB1LG_0LC0RF_1LA0RD_1LE0LD_0LB---_0RA0RF_1LB0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28960200). vm_cast_no_check (eq_refl (Some true)). Qed.
