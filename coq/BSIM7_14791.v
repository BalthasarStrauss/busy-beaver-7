(* BSIM7_14791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21741904410689 ops=24945844 p=12 *)
Lemma bsim_14791_00 : halts (TM_from_str "1RB0RA_0RC0RG_0LD0RE_1RE0LC_1LF1RA_0LD1LD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24945860). vm_cast_no_check (eq_refl (Some true)). Qed.
