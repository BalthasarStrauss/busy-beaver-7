(* BSIM7_3916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136244946320422 ops=22384231 p=12 *)
Lemma bsim_3916_00 : halts (TM_from_str "1RB0RG_1RC0LE_1RD1RE_1LE0LF_0LA0LD_0RC0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22384247). vm_cast_no_check (eq_refl (Some true)). Qed.
