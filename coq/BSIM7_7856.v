(* BSIM7_7856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41472584133 ops=32663529 p=12 *)
Lemma bsim_7856_00 : halts (TM_from_str "1RB1RD_1RC0LE_1LA1RG_0RC0RE_0RF1LG_1RD---_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32663545). vm_cast_no_check (eq_refl (Some true)). Qed.
