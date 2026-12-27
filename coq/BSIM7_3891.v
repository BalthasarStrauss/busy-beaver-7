(* BSIM7_3891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6526956503040 ops=20354269 p=8 *)
Lemma bsim_3891_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LA0RB_0LG1LE_1LF0LD_0LA0RG_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20354285). vm_cast_no_check (eq_refl (Some true)). Qed.
