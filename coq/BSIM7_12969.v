(* BSIM7_12969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42084711926868 ops=22557870 p=12 *)
Lemma bsim_12969_00 : halts (TM_from_str "1RB1RB_0RC0RE_1RD1LG_1LB1RD_---1RF_0RD0RA_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22557886). vm_cast_no_check (eq_refl (Some true)). Qed.
