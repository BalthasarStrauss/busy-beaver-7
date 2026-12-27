(* BSIM7_10048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34189157978513 ops=20239744 p=10 *)
Lemma bsim_10048_00 : halts (TM_from_str "1RB0LA_0RC0LG_1RD1LE_1LE0RG_1RF0LE_1LC0RA_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20239760). vm_cast_no_check (eq_refl (Some true)). Qed.
