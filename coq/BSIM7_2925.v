(* BSIM7_2925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15527440886389 ops=21413542 p=12 *)
Lemma bsim_2925_00 : halts (TM_from_str "1RB0RG_1RC0LD_1LD0RB_1RD0RE_1RA1LF_0LE0LF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21413558). vm_cast_no_check (eq_refl (Some true)). Qed.
