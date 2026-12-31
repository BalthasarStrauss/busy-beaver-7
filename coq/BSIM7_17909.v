(* BSIM7_17909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062505611186 ops=22019344 p=12 *)
Lemma bsim_17909_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RB_0LE---_1LA1LE_0LG1LD_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019360). vm_cast_no_check (eq_refl (Some true)). Qed.
