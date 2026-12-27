(* BSIM7_8437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91150632651 ops=39756107 p=12 *)
Lemma bsim_8437_00 : halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_1LD1LA_---1RF_0LF0RG_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39756123). vm_cast_no_check (eq_refl (Some true)). Qed.
