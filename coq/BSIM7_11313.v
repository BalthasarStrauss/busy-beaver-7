(* BSIM7_11313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157009708604386 ops=46821721 p=8 *)
Lemma bsim_11313_00 : halts (TM_from_str "1RB1RG_0RC1LF_1LD0RE_0LE0LE_1RA0RF_1LD0LD_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
