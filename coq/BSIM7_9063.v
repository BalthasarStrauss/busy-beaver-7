(* BSIM7_9063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55874116511711 ops=20913006 p=12 *)
Lemma bsim_9063_00 : halts (TM_from_str "1RB1LF_1LC0LA_1LD0LC_1RE1LG_1LB1RD_0LE1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20913022). vm_cast_no_check (eq_refl (Some true)). Qed.
