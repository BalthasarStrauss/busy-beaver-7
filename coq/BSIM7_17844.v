(* BSIM7_17844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57310823640239 ops=24931179 p=12 *)
Lemma bsim_17844_00 : halts (TM_from_str "1RB0LD_0RC0RB_0RD0LG_1RE1LF_1LA---_1LE0LG_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24931195). vm_cast_no_check (eq_refl (Some true)). Qed.
