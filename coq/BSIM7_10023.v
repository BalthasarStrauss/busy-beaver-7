(* BSIM7_10023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572000757763 ops=43740792 p=12 *)
Lemma bsim_10023_00 : halts (TM_from_str "1RB0LD_0RC0LF_0LD---_1LE0RB_1LA1LD_0RC1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
