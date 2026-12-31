(* BSIM7_15630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69950077189 ops=26907099 p=11 *)
Lemma bsim_15630_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1LE_1LG0LA_1RF0RD_---0RD_0LD1RE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 26907115). vm_cast_no_check (eq_refl (Some true)). Qed.
