(* BSIM7_17862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26373859499665 ops=25002376 p=12 *)
Lemma bsim_17862_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC---_0LF1LG_1LA0RD_1RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25002392). vm_cast_no_check (eq_refl (Some true)). Qed.
