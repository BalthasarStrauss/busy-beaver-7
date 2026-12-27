(* BSIM7_8388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8190237591472 ops=39401253 p=12 *)
Lemma bsim_8388_00 : halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE0RG_0RA1RF_---0LB_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39401269). vm_cast_no_check (eq_refl (Some true)). Qed.
