(* BSIM7_5745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67019677409753 ops=23281693 p=12 *)
Lemma bsim_5745_00 : halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1LA1LA_1RC0LC_0RG1RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23281709). vm_cast_no_check (eq_refl (Some true)). Qed.
