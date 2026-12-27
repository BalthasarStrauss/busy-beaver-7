(* BSIM7_6301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21707324559143 ops=26112598 p=8 *)
Lemma bsim_6301_00 : halts (TM_from_str "1RB1LC_1LC0LA_0LG1LD_1RE0LF_1LB1RF_1RE0RE_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26112614). vm_cast_no_check (eq_refl (Some true)). Qed.
