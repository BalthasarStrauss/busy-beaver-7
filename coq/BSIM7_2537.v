(* BSIM7_2537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9790440715176 ops=21631674 p=8 *)
Lemma bsim_2537_00 : halts (TM_from_str "1RB1LC_0LC1RB_0LA0RD_1RE0LD_1LA1RF_1RG0RE_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631690). vm_cast_no_check (eq_refl (Some true)). Qed.
