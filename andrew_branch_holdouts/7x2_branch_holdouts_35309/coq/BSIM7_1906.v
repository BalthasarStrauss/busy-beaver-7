(* BSIM7_1906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4788485481504 ops=7570075 p=12 *)
Lemma bsim_1906_00 : halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1LA0LD_0RC1RF_1RA---_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7570091). vm_cast_no_check (eq_refl (Some true)). Qed.
