(* BSIM7_5049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=213982744378 ops=31973547 p=7 *)
Lemma bsim_5049_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_1LA1LD_0RB0RF_1LF0LG_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31973563). vm_cast_no_check (eq_refl (Some true)). Qed.
