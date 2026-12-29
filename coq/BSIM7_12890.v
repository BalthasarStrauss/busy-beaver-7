(* BSIM7_12890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176921115178661 ops=35888786 p=12 *)
Lemma bsim_12890_00 : halts (TM_from_str "1RB0LD_1RC1LD_1LD1RE_1LG1LE_0LF0LA_0LA0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888802). vm_cast_no_check (eq_refl (Some true)). Qed.
