(* BSIM7_2050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98693249247 ops=29464083 p=12 *)
Lemma bsim_2050_00 : halts (TM_from_str "1RB1RF_1LC1LF_1RD1LC_---0RE_1RD1LA_1RA0RG_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29464099). vm_cast_no_check (eq_refl (Some true)). Qed.
