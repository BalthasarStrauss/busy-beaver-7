(* BSIM7_18380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668936258 ops=23030124 p=12 *)
Lemma bsim_18380_00 : halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1LA0RG_0RA0LF_1RG1LE_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23030140). vm_cast_no_check (eq_refl (Some true)). Qed.
