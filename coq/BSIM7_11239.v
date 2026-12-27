(* BSIM7_11239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36265086105102 ops=46657935 p=6 *)
Lemma bsim_11239_00 : halts (TM_from_str "1RB1LG_1LC1LD_1LE1LA_---0LB_1RF0RE_0LC1RE_0RG0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46657951). vm_cast_no_check (eq_refl (Some true)). Qed.
