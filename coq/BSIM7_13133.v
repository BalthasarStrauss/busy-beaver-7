(* BSIM7_13133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58034337545993 ops=23072899 p=10 *)
Lemma bsim_13133_00 : halts (TM_from_str "1RB1RA_0RC1LA_1LD0RG_1LE0LD_1RF1LC_---0LA_1RF1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23072915). vm_cast_no_check (eq_refl (Some true)). Qed.
