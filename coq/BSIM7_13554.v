(* BSIM7_13554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158329825395200 ops=28361471 p=12 *)
Lemma bsim_13554_00 : halts (TM_from_str "1RB0RE_1LC---_1LE0LD_1RE1LF_1RA1RG_0LE0LG_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28361487). vm_cast_no_check (eq_refl (Some true)). Qed.
