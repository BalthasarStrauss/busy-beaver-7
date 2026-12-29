(* BSIM7_15359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188917267 ops=26433871 p=12 *)
Lemma bsim_15359_00 : halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_0RG0RC_1LE0LF_1LA---_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
