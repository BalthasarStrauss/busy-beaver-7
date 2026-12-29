(* BSIM7_13249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211937111127167 ops=38501148 p=10 *)
Lemma bsim_13249_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LF1LA_---0RE_1LF1RG_0LA1LC_0RE0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38501164). vm_cast_no_check (eq_refl (Some true)). Qed.
