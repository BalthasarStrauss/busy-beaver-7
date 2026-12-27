(* BSIM7_2760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41961890870 ops=32022055 p=8 *)
Lemma bsim_2760_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LG1LA_1RE0RD_1RF0RG_1RA0RB_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32022071). vm_cast_no_check (eq_refl (Some true)). Qed.
