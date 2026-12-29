(* BSIM7_4739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84736627319892 ops=57170229 p=12 *)
Lemma bsim_4739_00 : halts (TM_from_str "1RB1LA_1RC0RD_1LA1RD_0RA1LE_0LF1RG_1LB0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57170245). vm_cast_no_check (eq_refl (Some true)). Qed.
