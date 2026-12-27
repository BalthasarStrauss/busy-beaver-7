(* BSIM7_7278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149566846347 ops=28753850 p=12 *)
Lemma bsim_7278_00 : halts (TM_from_str "1RB1RF_1RC0LA_0LD0RE_0LF1LE_0RG1LD_1RA1LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753866). vm_cast_no_check (eq_refl (Some true)). Qed.
