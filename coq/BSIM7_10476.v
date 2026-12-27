(* BSIM7_10476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29295878560 ops=44700735 p=6 *)
Lemma bsim_10476_00 : halts (TM_from_str "1RB0LC_1RC0LE_1LD0RG_---0LE_1RB0LF_1RE1LG_0LA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
