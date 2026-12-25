(* BSIM7_1255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34524495073203 ops=22575252 p=12 *)
Lemma bsim_1255_00 : halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LC0LD_1RA0RC_0RD0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22575268). vm_cast_no_check (eq_refl (Some true)). Qed.
