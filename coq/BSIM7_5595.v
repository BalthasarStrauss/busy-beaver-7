(* BSIM7_5595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117096876968 ops=29273977 p=12 *)
Lemma bsim_5595_00 : halts (TM_from_str "1RB1RG_1RC0LD_1RD1RE_1LB0LE_0RA0LF_1LE0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29273993). vm_cast_no_check (eq_refl (Some true)). Qed.
