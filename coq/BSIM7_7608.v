(* BSIM7_7608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63926517114913 ops=25822016 p=12 *)
Lemma bsim_7608_00 : halts (TM_from_str "1RB0LB_0LC1LE_---0LD_1LA1LA_1RG1RF_1RG1LF_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25822032). vm_cast_no_check (eq_refl (Some true)). Qed.
