(* BSIM7_208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18930043316103 ops=49671397 p=11 *)
Lemma bsim_208_00 : halts (TM_from_str "1RB0LE_0RC1RB_1RD1RB_1RE1RD_1LF0LG_1LA1LF_---0LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 49671413). vm_cast_no_check (eq_refl (Some true)). Qed.
