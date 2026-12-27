(* BSIM7_4598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19147089623126 ops=30858513 p=8 *)
Lemma bsim_4598_00 : halts (TM_from_str "1RB0LD_1RC0LF_0LA1RF_1LA0RE_1RD0RG_1RD1LC_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30858529). vm_cast_no_check (eq_refl (Some true)). Qed.
