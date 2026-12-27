(* BSIM7_3986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47508931662355 ops=31682850 p=10 *)
Lemma bsim_3986_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_1LA0LA_1RG1RF_1LA1RB_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31682866). vm_cast_no_check (eq_refl (Some true)). Qed.
