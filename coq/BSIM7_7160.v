(* BSIM7_7160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54931410938856 ops=29589218 p=12 *)
Lemma bsim_7160_00 : halts (TM_from_str "1RB1RC_1RC1LB_1LD0RG_---1LE_0LF1LF_0LA0LC_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29589234). vm_cast_no_check (eq_refl (Some true)). Qed.
