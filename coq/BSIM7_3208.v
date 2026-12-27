(* BSIM7_3208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6465620826457 ops=24819182 p=4 *)
Lemma bsim_3208_00 : halts (TM_from_str "1RB1LG_0RC0RA_1RD1RA_0LE0LE_0RF1LD_1LA---_0RG0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24819198). vm_cast_no_check (eq_refl (Some true)). Qed.
