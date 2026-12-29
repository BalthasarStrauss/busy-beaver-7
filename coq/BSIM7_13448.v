(* BSIM7_13448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146020652443004 ops=40447887 p=12 *)
Lemma bsim_13448_00 : halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_1LE0LD_0RA1LD_1RC0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40447903). vm_cast_no_check (eq_refl (Some true)). Qed.
