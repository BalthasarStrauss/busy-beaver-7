(* BSIM7_14168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38940776014 ops=24158877 p=12 *)
Lemma bsim_14168_00 : halts (TM_from_str "1RB1RC_0RC0RG_0LD1LF_1LE0LG_---1LF_1RG1LD_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24158893). vm_cast_no_check (eq_refl (Some true)). Qed.
