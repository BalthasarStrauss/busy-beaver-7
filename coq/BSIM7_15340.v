(* BSIM7_15340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112658937144 ops=25453368 p=7 *)
Lemma bsim_15340_00 : halts (TM_from_str "1RB0LD_1LC0RE_1LF1RA_1LA1LD_0RB0RF_1LB1LG_1RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25453384). vm_cast_no_check (eq_refl (Some true)). Qed.
