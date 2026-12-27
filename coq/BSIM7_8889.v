(* BSIM7_8889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13788590882593 ops=40957223 p=12 *)
Lemma bsim_8889_00 : halts (TM_from_str "1RB1RG_1RC0RD_1LD0LA_0LF0LE_1LD1LE_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40957239). vm_cast_no_check (eq_refl (Some true)). Qed.
