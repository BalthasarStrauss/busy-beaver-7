(* BSIM7_2116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1865481741 ops=8653486 p=12 *)
Lemma bsim_2116_00 : ~ halts (TM_from_str "1RB1RG_1RC0RB_1LD1LF_1RB1LE_1LC0LD_0LG0RE_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8653502). vm_cast_no_check (eq_refl (Some false)). Qed.
