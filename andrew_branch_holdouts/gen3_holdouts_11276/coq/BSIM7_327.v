(* BSIM7_327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192508870511 ops=1961992 p=12 *)
Lemma bsim_327_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1962008). vm_cast_no_check (eq_refl (Some true)). Qed.
