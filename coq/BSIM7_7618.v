(* BSIM7_7618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47058105179174 ops=26039879 p=8 *)
Lemma bsim_7618_00 : halts (TM_from_str "1RB0RG_1RC1LG_1RD---_1RE1RA_0RF1LF_1LG0RE_0LB0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26039895). vm_cast_no_check (eq_refl (Some true)). Qed.
