(* BSIM7_13161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35272468568210 ops=25725414 p=12 *)
Lemma bsim_13161_00 : halts (TM_from_str "1RB1LE_0RC0RF_1RD1RF_1LA1RG_1LA0LE_1RB0RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25725430). vm_cast_no_check (eq_refl (Some true)). Qed.
