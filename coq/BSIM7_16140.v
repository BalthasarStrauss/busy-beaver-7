(* BSIM7_16140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174065762393 ops=20399900 p=10 *)
Lemma bsim_16140_00 : halts (TM_from_str "1RB0RA_1LC0RE_---1LD_0RE1RG_1RA0LF_0LE0LB_0LA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20399916). vm_cast_no_check (eq_refl (Some true)). Qed.
