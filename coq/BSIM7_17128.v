(* BSIM7_17128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745842950 ops=21075990 p=12 *)
Lemma bsim_17128_00 : halts (TM_from_str "1RB1LA_1LC1RF_0RA1RD_0RG0RE_1LE0LA_1RB0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
