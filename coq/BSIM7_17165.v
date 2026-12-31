(* BSIM7_17165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140601679207009 ops=23879334 p=12 *)
Lemma bsim_17165_00 : halts (TM_from_str "1RB1LF_1LC0RE_0RB0LD_1LA0LE_1RB0LC_0LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23879350). vm_cast_no_check (eq_refl (Some true)). Qed.
