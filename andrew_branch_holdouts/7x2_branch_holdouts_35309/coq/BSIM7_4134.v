(* BSIM7_4134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302597669582 ops=44626423 p=12 *)
Lemma bsim_4134_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RF_0LG---_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44626439). vm_cast_no_check (eq_refl (Some true)). Qed.
