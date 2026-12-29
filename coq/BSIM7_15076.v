(* BSIM7_15076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27615713976 ops=26110489 p=12 *)
Lemma bsim_15076_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LC1LD_0LE---_0LF1LF_1RG1LE_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26110505). vm_cast_no_check (eq_refl (Some true)). Qed.
