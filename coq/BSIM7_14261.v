(* BSIM7_14261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57437164281792 ops=24240093 p=10 *)
Lemma bsim_14261_00 : halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_1LD0LE_1LF0LA_---1RB_0LB1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24240109). vm_cast_no_check (eq_refl (Some true)). Qed.
