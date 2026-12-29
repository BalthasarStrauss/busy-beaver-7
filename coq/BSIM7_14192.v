(* BSIM7_14192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=354064635558548 ops=24406997 p=12 *)
Lemma bsim_14192_00 : halts (TM_from_str "1RB1LG_1LC1RB_0RA1RD_1LA1LE_1LF0RE_0LB---_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24407013). vm_cast_no_check (eq_refl (Some true)). Qed.
