(* BSIM7_17019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668942386 ops=23519284 p=12 *)
Lemma bsim_17019_00 : halts (TM_from_str "1RB1LA_1LA1RC_0LG0LD_1RE1LC_1RF1RG_1LG0RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519300). vm_cast_no_check (eq_refl (Some true)). Qed.
