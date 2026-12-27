(* BSIM7_4560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63926506454239 ops=25822016 p=12 *)
Lemma bsim_4560_00 : halts (TM_from_str "1RB0LB_0LC1LE_---0LD_1LA1LA_1RF1LE_1LC0RG_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25822032). vm_cast_no_check (eq_refl (Some true)). Qed.
