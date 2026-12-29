(* BSIM7_13469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422005681794691 ops=42195434 p=12 *)
Lemma bsim_13469_00 : halts (TM_from_str "1RB0LG_1LC1RA_0LG0LD_1LE0LE_0RB1LF_---1RA_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42195450). vm_cast_no_check (eq_refl (Some true)). Qed.
