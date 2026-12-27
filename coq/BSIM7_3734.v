(* BSIM7_3734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773946716136 ops=29471585 p=12 *)
Lemma bsim_3734_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_0LF1RF_1RG---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
