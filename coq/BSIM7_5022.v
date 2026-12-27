(* BSIM7_5022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24924485427841 ops=27967555 p=7 *)
Lemma bsim_5022_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0LG_0LB1LD_1RB0RF_1LD0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27967571). vm_cast_no_check (eq_refl (Some true)). Qed.
