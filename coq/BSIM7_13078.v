(* BSIM7_13078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71126319681946 ops=34893487 p=12 *)
Lemma bsim_13078_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RG1LD_1LE1RA_1RB0LG_1RE0RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34893503). vm_cast_no_check (eq_refl (Some true)). Qed.
