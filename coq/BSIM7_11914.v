(* BSIM7_11914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325470648578 ops=34660970 p=12 *)
Lemma bsim_11914_00 : halts (TM_from_str "1RB1LB_1LC0LA_1RE1RD_1RF1LA_1RG0LC_0RA1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34660986). vm_cast_no_check (eq_refl (Some true)). Qed.
