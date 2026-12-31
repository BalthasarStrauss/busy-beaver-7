(* BSIM7_16651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83801836367728 ops=22636680 p=10 *)
Lemma bsim_16651_00 : halts (TM_from_str "1RB0RE_0RC0RC_1RD---_1LE0RC_1RF0LD_0RA0LG_0LD1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22636696). vm_cast_no_check (eq_refl (Some true)). Qed.
