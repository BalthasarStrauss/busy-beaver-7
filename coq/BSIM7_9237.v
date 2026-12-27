(* BSIM7_9237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55659782101700 ops=41514163 p=8 *)
Lemma bsim_9237_00 : halts (TM_from_str "1RB1LA_0LC1LG_1RE0RD_1LE1RC_1RF1RA_---0RG_1RD0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
