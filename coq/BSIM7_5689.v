(* BSIM7_5689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=835191030703 ops=36037872 p=9 *)
Lemma bsim_5689_00 : halts (TM_from_str "1RB1RF_1RC0RA_0LD0RE_1LA1LE_1LC0LC_0RD1RG_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36037888). vm_cast_no_check (eq_refl (Some true)). Qed.
