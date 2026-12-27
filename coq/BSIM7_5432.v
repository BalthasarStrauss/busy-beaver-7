(* BSIM7_5432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40292711750246 ops=30679363 p=12 *)
Lemma bsim_5432_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD1RD_1RB0LA_1RF1LA_0RD1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30679379). vm_cast_no_check (eq_refl (Some true)). Qed.
