(* BSIM7_2198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11441473851 ops=10627026 p=6 *)
Lemma bsim_2198_00 : halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1RE1LC_0LF0RE_0RD1LG_0LC0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 10627042). vm_cast_no_check (eq_refl (Some true)). Qed.
