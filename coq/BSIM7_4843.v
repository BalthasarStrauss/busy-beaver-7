(* BSIM7_4843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76837176147007 ops=31352652 p=12 *)
Lemma bsim_4843_00 : halts (TM_from_str "1RB1RE_0RC0LG_0LD1RE_1LE0LD_1RA0LF_1LB1LD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31352668). vm_cast_no_check (eq_refl (Some true)). Qed.
