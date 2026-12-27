(* BSIM7_9540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429454534290 ops=42645279 p=12 *)
Lemma bsim_9540_00 : halts (TM_from_str "1RB0LC_1LA0LD_0RD---_0LE1RG_1LF0RA_1LA1LE_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645295). vm_cast_no_check (eq_refl (Some true)). Qed.
