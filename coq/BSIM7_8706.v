(* BSIM7_8706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123695301922174 ops=40436404 p=12 *)
Lemma bsim_8706_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RA1RE_0RG1RF_1LG0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40436420). vm_cast_no_check (eq_refl (Some true)). Qed.
