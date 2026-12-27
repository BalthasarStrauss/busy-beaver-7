(* BSIM7_8032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151801457588163 ops=26077408 p=12 *)
Lemma bsim_8032_00 : halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0RE0RB_1RA0LE_0RG0RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26077424). vm_cast_no_check (eq_refl (Some true)). Qed.
