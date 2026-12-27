(* BSIM7_3842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80649177861290 ops=28301388 p=8 *)
Lemma bsim_3842_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD0RE_1LE1RE_1LA1RA_0RG1LC_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28301404). vm_cast_no_check (eq_refl (Some true)). Qed.
