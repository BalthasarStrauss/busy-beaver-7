(* BSIM7_3177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123687458 ops=26430241 p=12 *)
Lemma bsim_3177_00 : halts (TM_from_str "1RB1RC_1LC0RA_1LF1RD_1RC0LE_1LA1LD_---1LG_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26430257). vm_cast_no_check (eq_refl (Some true)). Qed.
