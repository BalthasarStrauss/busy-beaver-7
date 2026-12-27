(* BSIM7_3938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57310852145273 ops=24931179 p=12 *)
Lemma bsim_3938_00 : halts (TM_from_str "1RB0LD_0RC0RB_0RD0LE_1RE1LF_1LA1LE_0LG0LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24931195). vm_cast_no_check (eq_refl (Some true)). Qed.
