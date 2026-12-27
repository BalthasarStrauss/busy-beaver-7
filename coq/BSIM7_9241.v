(* BSIM7_9241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277502506828 ops=41514163 p=8 *)
Lemma bsim_9241_00 : halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LE1RF_1RG1RA_1RE0RD_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514179). vm_cast_no_check (eq_refl (Some true)). Qed.
