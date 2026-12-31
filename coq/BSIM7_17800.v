(* BSIM7_17800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6739805399537 ops=21279987 p=10 *)
Lemma bsim_17800_00 : halts (TM_from_str "1RB1LC_1RC0RE_1LA0RD_0RG1RB_1LF1RE_0LA0LE_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21280003). vm_cast_no_check (eq_refl (Some true)). Qed.
