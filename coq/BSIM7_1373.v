(* BSIM7_1373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45561083150 ops=23044345 p=12 *)
Lemma bsim_1373_00 : halts (TM_from_str "1RB1LA_0LA0RC_1LD1LA_0LE0RB_1RF1LE_1RG1RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23044361). vm_cast_no_check (eq_refl (Some true)). Qed.
