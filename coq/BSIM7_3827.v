(* BSIM7_3827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74550297308351 ops=26041879 p=10 *)
Lemma bsim_3827_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD1RE_1LA0LD_0RD0RF_1RG---_1RB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26041895). vm_cast_no_check (eq_refl (Some true)). Qed.
