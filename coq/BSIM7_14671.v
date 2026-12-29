(* BSIM7_14671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25449849047443 ops=21309043 p=12 *)
Lemma bsim_14671_00 : halts (TM_from_str "1RB1LA_1LC0LF_0LA1RD_0RE1RE_1RC1RD_1LG1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309059). vm_cast_no_check (eq_refl (Some true)). Qed.
