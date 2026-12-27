(* BSIM7_4632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1023089576498 ops=20869562 p=2 *)
Lemma bsim_4632_00 : halts (TM_from_str "1RB0RE_0RC0RG_0LD1RE_1LE0LF_1RA0LD_1LD1LD_1RB---") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 20869578). vm_cast_no_check (eq_refl (Some true)). Qed.
