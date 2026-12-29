(* BSIM7_13727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4351301496432 ops=20354269 p=8 *)
Lemma bsim_13727_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LA0RB_1LG1LE_1LF0LD_0LA1LF_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20354285). vm_cast_no_check (eq_refl (Some true)). Qed.
