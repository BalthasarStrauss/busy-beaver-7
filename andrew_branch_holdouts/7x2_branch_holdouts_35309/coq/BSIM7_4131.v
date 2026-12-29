(* BSIM7_4131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104248155986263 ops=44505028 p=12 *)
Lemma bsim_4131_00 : halts (TM_from_str "1RB0LF_0LC0RC_1RE1LD_1LB0LG_0RA0RE_0RC0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44505044). vm_cast_no_check (eq_refl (Some true)). Qed.
