(* BSIM7_4771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129178457322 ops=58664156 p=12 *)
Lemma bsim_4771_00 : halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RA0LC_0LF1RE_1RE1LG_1LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58664172). vm_cast_no_check (eq_refl (Some true)). Qed.
