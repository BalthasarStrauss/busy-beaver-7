(* BSIM7_14211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219608719175 ops=24590846 p=8 *)
Lemma bsim_14211_00 : halts (TM_from_str "1RB0LC_0RC0RA_1LD0RA_1LE0LG_1LG0LF_0RB---_1LA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24590862). vm_cast_no_check (eq_refl (Some true)). Qed.
