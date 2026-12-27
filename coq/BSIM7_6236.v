(* BSIM7_6236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2863381241719 ops=37909314 p=8 *)
Lemma bsim_6236_00 : halts (TM_from_str "1RB1LD_1LC0RD_0LD0LB_0RE0LB_1RF0LC_0RA1RG_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37909330). vm_cast_no_check (eq_refl (Some true)). Qed.
