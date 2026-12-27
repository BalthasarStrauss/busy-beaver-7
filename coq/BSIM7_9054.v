(* BSIM7_9054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245180500288 ops=41411847 p=12 *)
Lemma bsim_9054_00 : halts (TM_from_str "1RB1RE_1LC1RG_0LF1RD_0RA1LE_0LB0LE_0RD0LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411863). vm_cast_no_check (eq_refl (Some true)). Qed.
