(* BSIM7_6085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106317604331278 ops=21214540 p=12 *)
Lemma bsim_6085_00 : halts (TM_from_str "1RB0LA_1RC0RE_1LD1RF_---1LE_1LC1LA_1RA0RG_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21214556). vm_cast_no_check (eq_refl (Some true)). Qed.
