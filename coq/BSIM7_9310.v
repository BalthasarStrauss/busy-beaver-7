(* BSIM7_9310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568834665 ops=41728003 p=12 *)
Lemma bsim_9310_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RG1RE_1RC0RF_1RD1RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41728019). vm_cast_no_check (eq_refl (Some true)). Qed.
