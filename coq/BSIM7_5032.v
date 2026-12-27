(* BSIM7_5032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12284561694230 ops=29182432 p=9 *)
Lemma bsim_5032_00 : halts (TM_from_str "1RB0RA_0RC1RA_1RD1RG_1LE0LD_0LF0LD_0RG---_1LA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29182448). vm_cast_no_check (eq_refl (Some true)). Qed.
