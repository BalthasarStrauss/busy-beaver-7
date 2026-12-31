(* BSIM7_17677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25298805375199 ops=24870038 p=12 *)
Lemma bsim_17677_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD0LB_1LA0LD_1RF---_0RG1RF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24870054). vm_cast_no_check (eq_refl (Some true)). Qed.
