(* BSIM7_2209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63724656966475 ops=31122253 p=12 *)
Lemma bsim_2209_00 : halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LE0LD_0RG0LF_0RF1RC_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31122269). vm_cast_no_check (eq_refl (Some true)). Qed.
