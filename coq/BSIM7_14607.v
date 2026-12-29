(* BSIM7_14607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98433852789 ops=25403905 p=12 *)
Lemma bsim_14607_00 : halts (TM_from_str "1RB1LC_1RC0RE_0LD1RF_1LA1LD_0RG0LA_1LB1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25403921). vm_cast_no_check (eq_refl (Some true)). Qed.
