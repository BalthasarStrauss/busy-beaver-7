(* BSIM7_12116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32365279254106 ops=24217357 p=7 *)
Lemma bsim_12116_00 : halts (TM_from_str "1RB0LA_1LB0RC_1RD0LD_1LA1RE_1LF---_0RG1RF_0RD1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24217373). vm_cast_no_check (eq_refl (Some true)). Qed.
