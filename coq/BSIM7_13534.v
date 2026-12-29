(* BSIM7_13534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=236857107340450 ops=26042372 p=12 *)
Lemma bsim_13534_00 : halts (TM_from_str "1RB1LF_0RC1RD_1LA0RG_0LE---_0LA0LF_1LE1RF_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26042388). vm_cast_no_check (eq_refl (Some true)). Qed.
