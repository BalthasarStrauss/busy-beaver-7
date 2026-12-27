(* BSIM7_8235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169013040457573 ops=38532383 p=12 *)
Lemma bsim_8235_00 : halts (TM_from_str "1RB1LG_1RC0RG_0LD0LC_1RD0RE_0RF1RA_1LF1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38532399). vm_cast_no_check (eq_refl (Some true)). Qed.
