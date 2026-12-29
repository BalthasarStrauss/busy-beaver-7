(* BSIM7_14982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37069026681927 ops=26139904 p=8 *)
Lemma bsim_14982_00 : halts (TM_from_str "1RB1LC_0LA1LB_1LD0LF_1LE0LG_1RF0RE_0LB1RE_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26139920). vm_cast_no_check (eq_refl (Some true)). Qed.
