(* BSIM7_4123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73330854009366 ops=34270742 p=10 *)
Lemma bsim_4123_00 : halts (TM_from_str "1RB0LC_1LA1LD_1LD0LC_1RE1LF_0RB0RE_0LG---_1LC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34270758). vm_cast_no_check (eq_refl (Some true)). Qed.
