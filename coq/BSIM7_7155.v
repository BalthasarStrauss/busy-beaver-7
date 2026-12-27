(* BSIM7_7155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202792 ops=28753958 p=12 *)
Lemma bsim_7155_00 : halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LB_1RF0LG_1LA1RE_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753974). vm_cast_no_check (eq_refl (Some true)). Qed.
