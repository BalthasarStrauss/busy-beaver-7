(* BSIM7_5311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61380280067528 ops=33999133 p=12 *)
Lemma bsim_5311_00 : halts (TM_from_str "1RB0RF_0RC0LF_0LD---_1LE1LG_1RA0LD_0RE1RD_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33999149). vm_cast_no_check (eq_refl (Some true)). Qed.
