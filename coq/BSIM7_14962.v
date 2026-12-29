(* BSIM7_14962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60317727903529 ops=23281693 p=12 *)
Lemma bsim_14962_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RG0LD_1LE1LA_1RB---_1RC0LC_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23281709). vm_cast_no_check (eq_refl (Some true)). Qed.
