(* BSIM7_6447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4916612435183 ops=29865552 p=8 *)
Lemma bsim_6447_00 : halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LA1RE_1LG1LF_---0LC_0LC1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
