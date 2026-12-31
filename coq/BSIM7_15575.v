(* BSIM7_15575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29021566406683 ops=24393087 p=12 *)
Lemma bsim_15575_00 : halts (TM_from_str "1RB0LD_1RC1RA_1LD0RA_---0RE_0RE1LF_0LG0LF_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24393103). vm_cast_no_check (eq_refl (Some true)). Qed.
